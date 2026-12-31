#!/usr/bin/env python3
"""Fail closed on unfinished proofs, custom axioms, or native evaluation in the models."""
import pathlib
import re
import sys

root = pathlib.Path(__file__).resolve().parents[1]
errors = []
for source in sorted((root / "NeuraleseVerify").glob("*.lean")):
    text = source.read_text()
    if re.search(r"(?m)^\s*(?:axiom|sorry)\b|\b(?:sorry|admit)\b", text):
        errors.append(f"{source.name}: unfinished proof or custom axiom")
    if re.search(r"decide\s+\+native|native_decide|\bunsafe\b|@\[implemented_by|@\[extern", text):
        errors.append(f"{source.name}: native or unsafe evaluation")
if errors:
    print("\n".join(errors), file=sys.stderr)
    sys.exit(1)
print("model sources require kernel checking only")
