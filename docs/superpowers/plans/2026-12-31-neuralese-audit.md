# Neuralese audit implementation plan

**Goal:** Recheck the Neuralese formal models using the source-built Lean stage1 and report precisely which repository claims and implementations they cover.

**Architecture:** Keep the audit and changes in this verification repository. Record source commit IDs and dirty working trees; distinguish mathematical models, functional conformance, and empirical evidence. Never infer whole-repository correctness from a model theorem or passing test.

**Execution:** Inline, as approved by the user's “go”.

## Checklist

- [x] Inventory local Neuralese repositories, toolchain and pre-existing changes.
- [x] Reproduce the original verification suite on Lean 4.39.0-pre in a separate build directory.
- [x] Make verification fail closed on incomplete proofs, native-computation axioms and failed commands; test the rejection paths.
- [x] Recheck existing theorems, preserving their actual assumptions and documenting unsupported generalizations.
- [x] Record every theorem's actual axioms rather than scanning a sample.
- [x] Compare formal models to implementation entry points and repository claims, including scientific benchmark and hub repositories.
- [x] Record available functional tests as not rerun in this Lean/source-model audit; see AUDIT.md.
- [x] Produce a per-repository report with paths, commit IDs, findings, evidence and limits.
- [x] Verify the audit tooling and final results, commit only this task's changes, and push them to GitHub.

## Constraints

- Preserve pre-existing JEPA, JKO and SDK working-tree changes.
- Use existing Lean/Rust/Python/JavaScript test entry points when possible.
- Cryptographic portions are limited to functional correctness/interoperability; no cryptanalytic weakness discovery or assessment.
- A rational toy model, an arithmetic identity and a numerical experiment are different kinds of evidence.
- Snapshot directories are not automatically covered: compare provenance or label them unverified.
