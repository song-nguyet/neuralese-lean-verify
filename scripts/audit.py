#!/usr/bin/env python3
"""Build exact Lean models and reject unapproved transitive axioms."""

import argparse
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys


ROOT = pathlib.Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check_axioms(records, expected):
    errors = []
    seen = set()
    if not records or not expected:
        errors.append("empty theorem audit")
    for record in records:
        name = record["name"]
        if name in seen:
            errors.append(f"duplicate theorem: {name}")
        seen.add(name)
        for axiom in record["axioms"]:
            if axiom not in ALLOWED_AXIOMS:
                errors.append(f"{name}: unapproved axiom {axiom}")
    for name in sorted(expected - seen):
        errors.append(f"missing theorem: {name}")
    for name in sorted(seen - expected):
        errors.append(f"unexpected theorem: {name}")
    return errors


def theorem_names():
    names = set()
    for source in sorted((ROOT / "NeuraleseVerify").glob("*.lean")):
        text = source.read_text()
        namespace = re.search(r"^namespace (\S+)", text, re.MULTILINE)
        if namespace is None:
            raise RuntimeError(f"no namespace in {source}")
        if source.name == "Basic.lean":
            continue
        for name in re.findall(r"^theorem\s+(\S+)", text, re.MULTILINE):
            if not name.startswith("_"):
                names.add(f"{namespace.group(1)}.{name}")
    return names


def run(command, env, log):
    with log.open("w") as output:
        result = subprocess.run(command, cwd=ROOT, env=env, stdout=output, stderr=subprocess.STDOUT)
    if result.returncode:
        print(log.read_text(errors="replace")[-18000:], file=sys.stderr)
        raise RuntimeError(f"command failed ({result.returncode}); log: {log}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=pathlib.Path)
    args = parser.parse_args()
    env = os.environ.copy()
    if args.lean_bin:
        env["PATH"] = str(args.lean_bin.resolve()) + os.pathsep + env["PATH"]
    if shutil.which("lake", path=env["PATH"]) is None:
        raise RuntimeError("lake is missing; activate the requested Lean toolchain")
    env.setdefault("LEAN_NUM_THREADS", "2")
    output = ROOT / ".lake" / "audit-stage1"
    output.mkdir(parents=True, exist_ok=True)
    config = output / "lakefile.toml"
    config.write_text('''name = "neuralese-stage1-audit"
buildDir = ".lake/audit-stage1/build"
defaultTargets = ["neuralese-verify", "axiom-report"]
[[lean_lib]]
name = "NeuraleseVerify"
[[lean_exe]]
name = "neuralese-verify"
root = "Main"
[[lean_exe]]
name = "axiom-report"
root = "AuditMain"
''')
    lake = ["lake", "-f", str(config)]
    check_source = ROOT / "scripts" / "check_source.py"
    run([sys.executable, str(check_source)], env, output / "source-check.log")
    run(lake + ["--no-cache", "build"], env, output / "build.log")
    run(lake + ["exe", "axiom-report"], env, output / "axioms.jsonl")
    records = [json.loads(line) for line in (output / "axioms.jsonl").read_text().splitlines() if line.strip()]
    expected = theorem_names()
    errors = check_axioms(records, expected)
    version = subprocess.check_output(["lean", "--version"], env=env, text=True).strip()
    summary = {"toolchain": version, "theorems": len(records), "allowed_axioms": sorted(ALLOWED_AXIOMS), "errors": errors}
    (output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    if errors:
        return 1
    run(lake + ["exe", "neuralese-verify"], env, output / "models.log")
    print(f"PASS: {len(records)} declarations audited; logs: {output}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, RuntimeError) as error:
        print(f"ERROR: {error}", file=sys.stderr)
        sys.exit(1)
