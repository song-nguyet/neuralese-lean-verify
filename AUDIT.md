# Neuralese Lean 4 Audit — 2026-12-31

**Auditor:** OpenCode, using source-built Lean **4.39.0-pre** at
`~/projects/lean4/build/release/stage1` (Android ARM64, commit `67213c78`).
**Suite:** `neuralese-lean-verify`, branch `audit-stage1-2026-12-31`.

## What was checked

1. Rebuilt and audited every Lean theorem in this repository with
   `decide +kernel` instead of `decide +native`.
2. Checked **all 397 model declarations** with a Lean program
   (`AuditMain.lean`) that reads private module data and collects transitive
   axioms. Result: **0 errors**, only Lean's standard axioms
   `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`, no native
   evaluation axiom, no custom `axiom`.
3. Added `UniversalCognitiveBus.lean` for the 13th core repository
   (`universal-cognitive-bus`) that was missing from the earlier 13-module suite.
4. Fixed three audit gaps in the Lean suite: added the Lawvere–Tierney meet axiom, an explicit Sheaf triangle Hodge decomposition, and exact `√2` CHSH/dephasing algebra in `Q2 = ℚ[√2]`.
5. Compared each Lean model against the corresponding Rust/Python/JavaScript
   implementation and recorded the limitations below. This is a **model audit**,
   not a proof of implementation equivalence or an empirical reproduction.

Reproduce:

```sh
cd ~/projects/neuralese-lean-verify
./verify.sh
```

The audit command writes `toolchain`, theorem count, allowed axioms and error
list to `.lake/audit-stage1/summary.json`.

## Repository inventory (working tree scan)

| Repository | Git HEAD | State at audit | Lean model |
|---|---:|---|---|
| `ads-cft-neuralese` | `e35ad82` | clean | `AdSCFT.lean` |
| `axiom-latentshark` | `2156270` | clean | `AxiomShark.lean` |
| `category-topos-neuralese` | `8f9c5bb` | clean | `CategoryTopos.lean` |
| `holoneuralese` | `c6d30b4` | clean | `HoloNeuralese.lean` |
| `holoneuralese-science` | `b6dacb5` | clean | none (empirical-only lab) |
| `jepa-neuralese` | `48c4271` | **pre-existing modified working tree** | `JEPA.lean` (satellite) |
| `jko-neuralese` | `83b9416` | clean + 2 untracked Python files | `JKO.lean` |
| `koopman-neuralese` | `0bcd547` | clean | `KoopmanMFG.lean` |
| `neuralese-pocket-lab` | `60635e5` | clean | `PocketLab.lean` |
| `neuralese-sdk` | `9e71522` | **pre-existing modified working tree** | `NeuraleseSDK.lean` |
| `neuralese-stego-sspj` | `b4be764` | clean | `SSPJ.lean` |
| `quantum-fisher-neuralese` | `9288c59` | clean | `QuantumFisher.lean` |
| `sheaf-neuralese` | `fcf3b91` | clean | `SheafCohomology.lean` |
| `universal-cognitive-bus` | `9e38c37` | clean | `UniversalCognitiveBus.lean` |
| `yang-mills-rg-neuralese` | `9597c00` | clean | `YangMillsRG.lean` |
| `song-nguyet.github.io` (hub) | `ec9b891` | clean | none |

`neuralese-remediation` is a non-git snapshot copy of the 13 core repositories;
it has no independent code to verify. `holoneuralese-science` is a benchmark
workbench, not one of the 13 core repos.

## Findings by repository

### 1. `neuralese-stego-sspj` — `SSPJ.lean`
- **Proved:** 2-D rational projector `P(h)=(h.par,0)`, `Q(h)=(0,h.perp)`;
  idempotence, orthogonality, Pythagoras, contraction; abstract `sspj` channel
  `D(h)=(h.par, γ h.perp + σ ξ.perp)`; principal invariance; all-hop invariance;
  tail annihilation for `γ=σ=0`.
- **Audit finding (important):** the Lean `sspj` definition **bakes in**
  principal preservation by defining the first coordinate as unchanged.
  `P(D h)=P h` is therefore close to a definitional identity, not a proof about
  the high-dimensional Gram-SVD implementation in `spectral_geometry.py` /
  `defenses.py`. The model does not cover floating-point error, rank selection,
  STMS/QIM, KL bounds, adaptive-rank attacks, or the empirical 100%/5% results.
- **Status:** algebraic model passes; implementation equivalence **not proved**.

### 2. `axiom-latentshark` — `AxiomShark.lean`
- **Proved:** equality symmetry/transitivity/congruence; one-hop, double-hop and
  all-n-hop SSPJ principal invariance by induction on `Nat`.
- **Audit finding:** these mirror `proofs/sspj_certificates.pf` and
  `proofs/inductive_nat_sspj.pf`, but use the concrete 2-D `SSPJ.lean` operator.
  They do **not** verify the Rust `proofs/*.pf` parser, De Bruijn kernel,
  `crosscoder-gdb`, or the ProofForge implementation. As in SSPJ, one-step
  invariance is true by construction of the model.
- **Status:** certificate statements pass in Lean; ProofForge implementation
  remains untested here.

### 3. `holoneuralese` — `HoloNeuralese.lean`
- **Proved:** `C₄` cyclic convolution with delta/shift inverse, exact round-trip
  unbinding, isometry and injectivity; abstract group theorem
  `unbind_exact_abstract`; 2×2 rational rotation norm/inverse/composition.
- **Audit finding:** `unbind_exact_abstract` assumes the inverse law
  `op u uinv = delta` as a hypothesis; it does not prove that
  `sample_unitary_vector` produces a convolution inverse in the actual RFFT
  implementation (arbitrary even dimension). Concrete proofs use only the
  shift element of `C₄`, not arbitrary unitary Fourier phases, 1024-D vectors,
  Weiszfeld consensus, `ntp1-zk://` cryptography, or MCP tools.
- **Status:** algebraic fragments pass; full RFFT/HRR claim **not proved**.

### 4. `category-topos-neuralese` — `CategoryTopos.lean`
- **Proved:** exact 5-world causal site: 9 sieves, 729/729 Heyting adjunction
  triples, 7 excluded-middle failures, Glivenko double negation, Lawvere-Tierney
  sample properties, plus a general Heyting adjunction and Glivenko theorem.
- **Audit finding (resolved 2026-12-31):** `lawvere_tierney_axioms` previously
  omitted meet preservation. Added and proved
  `lawvere_tierney_meet : j(a ∧ b) = j(a) ∧ j(b)` for all sieves; the combined
  theorem now covers top, idempotence, meet preservation, and monotonicity.
  The finite model covers the 5-world Heyting algebra only; Kan horn/π₂ and
  monoidal numerical claims are still not in Lean.
- **Status:** 5-world Heyting core + complete LT axioms pass.

### 5. `sheaf-neuralese` — `SheafCohomology.lean`
- **Proved:** scalar triangle sheaf cochain complex `δ₁∘δ₀=0`; `H⁰` constant
  iff `δ₀=0`; exact/coexact orthogonality; conditional Hodge energy split;
  90°-rotation holonomy has trivial fixed space.
- **Audit finding (improved 2026-12-31):** added the explicit scalar-triangle
  Hodge decomposition `y = hodgeExact y + hodgeCoexact y` with
  `hodgeExact y ∈ im δ₀`, `hodgeCoexact y ∈ im δ₁ᵀ`, orthogonality, and
  Pythagorean energy conservation (`hodge_energy_decomposition`). The model is
  still a 3-vertex scalar identity-restriction triangle; it does not prove the
  arbitrary-graph, `O(d)`-restriction, pseudoinverse/rank/Betti claims of the
  Rust implementation.
- **Status:** triangle cochain + explicit Hodge core pass; general O(d) sheaf
  claims **not proved**.

### 6. `yang-mills-rg-neuralese` — `YangMillsRG.lean`
- **Proved:** 3×3 rational matrix associativity/identity/cyclic trace;
  `SO(2)`-in-`SO(3)` xy-rotation orthogonal and compositional; Wilson
  plaquette trace gauge invariance for arbitrary invertible `G_i`; pair-sum
  decimation charge conservation.
- **Audit finding:** `rot3` is a single rotation in the xy plane, not full
  Rodrigues `SO(3)` with arbitrary axis-angle and `so(3)` gradient flow; the
  RG theorem is a 4→2 pair-sum toy, not the repository's 5-octave RG
  decimation. Numerical gauge drift, annealing, and 99.99% UV-suppression
  results are not formalised.
- **Status:** lattice gauge algebraic core passes; full SO(3)/RG runtime and
  empirical claims **not verified**.

### 7. `quantum-fisher-neuralese` — `QuantumFisher.lean`
- **Proved (updated 2026-12-31):** in exact algebraic numbers `a+b√2` over
  `Rat`, Bell state has `Tr=1`, `<Z⊗Z>=1`, exact CHSH value `2√2`
  (`(2√2)²=8>4`); the four-Kraus local-Z dephasing channel maps Bell state to
  diagonal, gives exact CHSH `√2` (`(√2)²=2≤4`), preserves trace and
  `<Z⊗Z>`, kills `ρ03`, is idempotent; rational Hellinger witness
  (`a·b=8/9`, squared distance `2/9`).
- **Audit finding (remaining):** exact `2√2`/`√2` values now match the
  repository's Tsirelson-angle CHSH values, but the model uses a discrete
  Kraus average rather than the continuous GKSL Lindblad ODE integrated by
  RK4. Not proved: Lindblad ODE/RK4, QFI/SLD/QCRB, Fisher-Rao geodesic numeric
  integration, natural-gradient benchmark, arbitrary state/angle.
- **Status:** exact algebraic Bell/dephasing values pass; continuous quantum/PDE
  implementation **not verified**.

### 8. `ads-cft-neuralese` — `AdSCFT.lean`
- **Proved:** rational Lorentz boost preserves `Q=t²−x²−y²` and Minkowski
  bilinear form; 2×2 Givens orthogonal, norm-preserving, inverse reconstructs;
  `64/4=16`.
- **Audit finding:** the integration `integrate_rt_geodesic_length` /
  Calabrese-Cardy log/trig entropy, strong subadditivity, and 64→4 4-layer
  Givens/Haar tensor network are not proved. MERA model only checks a single
  2×2 Givens and an arithmetic ratio.
- **Status:** hyperbolic boost/Givens algebra passes; RT entropy and full MERA
  network **not verified**.

### 9. `koopman-neuralese` — `KoopmanMFG.lean`
- **Proved:** pullback `K_F g = g∘F` linearity and iteration; EDMD conditional
  exact linearization (`T(Ψ x)=Ψ(F x) ⇒ Tⁿ(Ψx)=Ψ(Fⁿx)`); Boltzmann policy
  normalization; two-cell Fokker-Planck mass; 9-element lift length.
- **Audit finding:** `T` exactness is an assumption; the Lean model does not
  implement the EDMD Gram/ridge/Gaussian-elimination fit or prove its RMSE
  precision gain. Mean-field game is two-state toy mass conservation, not
  HJB/Fokker-Planck Nash exploitability.
- **Status:** abstract linearization identity passes; fitted EDMD and MFG
  numerics **not verified**.

### 10. `jko-neuralese` — `JKO.lean`
- **Proved:** quadratic-potential proximal step `x/(1+τk)` energy-dissipation
  identity; per-step and finite-trajectory energy monotonicity; 2-cell mass;
  two-outcome Gibbs normalization.
- **Audit finding:** the repository claims Helmholtz free energy with
  `ρ log ρ`, Kramers double-well tunneling, 1D/2D JKO ADI, entropic
  Schrödinger bridge/Sinkhorn, and W2 costs. The Lean `V=kx²/2` model contains
  no log entropy, no double well, no PDE discretisation, and no W2 coupling;
  `gibbs2` is an auxiliary 2-state model not used by the Rust core.
- **Status:** convex quadratic proximal algebra passes; claimed thermodynamic
  JKO/Schrödinger implementation **not verified**.

### 11. `jepa-neuralese` — `JEPA.lean` (satellite, not core 13)
- **Proved:** Cauchy–Schwarz and its equality case on every finite rational
  coordinate space; squared correlation bounded by one, with equality exactly
  for nonzero proportional vectors. The scalar least-squares predictor through
  the origin has an exact excess-loss formula and a unique optimal coefficient
  whenever the predictor vector is nonzero. For a zero predictor the loss is
  constant for every coefficient. With positive scalar ridge regularization,
  the exact excess loss is `(⟨u,u⟩ + λ)(s - s*)²`, and the minimizer is unique
  even for a zero predictor or zero-dimensional vectors. The ridge-shrunk
  squared correlation `ridgeCorrSq` is nonnegative for `λ > 0`, at most one for
  every `λ ≥ 0` (reducing to `corrSq` at `λ = 0`), strictly below one for
  positive ridge, zero exactly when the unregularized covariance is zero,
  symmetric in its two vectors, invariant under sign changes of either
  vector, nonincreasing as the positive ridge parameter increases, bounded
  above by the unregularized correlation for `λ ≥ 0`, invariant under
  simultaneous sign changes of both vectors, and handles zero dimension. The finite dot product also has
  additivity and scalar homogeneity laws on both arguments.
- **Scope:** The symbolic model works with exact rational inputs. The Rust f32
  Jacobi eigensolver, ridge whitening, spectral CCA and empirical claims have
  not been mechanically verified against this model.

### 12. `neuralese-sdk` — `NeuraleseSDK.lean`
- **Proved:** field-sum frame lengths 52/76 arithmetic; wire versions
  `0x02..0x05`; `SPEC_V01` magic/version/flags/dimensions/witness fields;
  ported `keyed_mac64` matches official v0.1 tag and rejects one-bit payload
  tamper; v0.4 wire version constant.
- **Audit finding:** v0.1 only concretely tested. NTP v0.2 HMAC-SHA-256,
  v0.3 HKDF/ChaCha20-Poly1305 AEAD, v0.4 X25519/epoch ratchet, Python wheel,
  proxy, safetensors, MCP, WGSL are not ported/verified here. Repository has
  pre-existing modified core files at audit time (not touched).
- **Status:** v0.1 header/MAC vector passes; v0.2–v0.4 codecs and ecosystem
  implementation **not verified**.

### 13. `neuralese-pocket-lab` — `PocketLab.lean`
- **Proved:** ported RFC 7748 X25519: §5.2 vector #1, §6.1 Alice/Bob DH and
  public keys, low-order all-zero result; 76-byte/header checks for
  `VEC_V02/03/04`.
- **Audit finding:** README claims 15/15 crypto vectors; Lean checks 4 broad
  items (X25519 family + 3 frame headers). HMAC-SHA-256, HKDF, ChaCha20,
  Poly1305, AEAD tag/open, v0.2/03/04 decrypt parity, tamper/reflection
  rejection, Tuned Lens, Android app and Tuned Lens UI are not verified here.
- **Status:** X25519/header subset passes; remaining 11 self-test items and
  APK behavior **not verified**.

### 14. `universal-cognitive-bus` — `UniversalCognitiveBus.lean`
- **Proved (new):** double-negation sheafification idempotent on all 32
  masks and fixes top; `rot3` xy-block and the full two-angle `R_z(α)R_x(β)`
  rotation preserve 3-vector norm; orthogonal 2-D transport preserves inner
  product; `64/4=16`.
- **Audit finding:** 64-D MERA, full SO(3) two-angle rotation/Casimir
  descriptor, Lawvere–Tierney meet axiom, `K=3` learned multi-slot bus,
  checkpoint, C15 erasure experiment, and NeuraleseBench-v2 are not covered.
- **Status:** algebraic fragments pass; learned/empirical claims **not
  verified**.

### 15. `holoneuralese-science` and hub
- `holoneuralese-science` is a benchmark/falsification workbench with JSONL
  outputs; no Lean model and no formal theorem claimed. `song-nguyet.github.io`
  is the documentation/claims hub; its claim ledger is empirical, not a Lean
  target.

## Cross-cutting findings

1. **Do not read `lake build` success as full repository verification.** The
   Lean models prove algebraic identities about hand-written simplified
   definitions; none mechanically extracts or refines the Rust, Python, C,
   WASM or JavaScript implementations.
2. **Some theorems are tautological by model design** (notably SSPJ principal
   invariance, Holo abstract unbinding's inverse premise, JKO quadratic
   potential, UCB 2-D blocks). They are valid Lean theorems, but their evidence
   strength for the implemented systems is limited.
3. **No native axioms remain:** all 397 live model theorem declarations use only
   `propext`, `Classical.choice`, and `Quot.sound` (plus no `sorryAx`).
   The previous `decide +native` annotations were converted to `decide +kernel`
   and the full transitive audit passes.
4. **Empirical claims were not rerun in this audit:** benchmark scores, LLM
   probe percentages, RMSE, timings, 15/15 JS vectors, and published 30-layer
   relay results require running the respective Rust/Python/Node suites with
   their data/weights; this is outside a Lean proof audit.
5. **Working-tree hygiene:** JEPA and SDK had pre-existing modifications, and
   JKO had two untracked Python files at audit time. The audit did not modify
   them; results strictly apply to the clean commit SHAs above, not to those
   dirty changes.

## Upstream functional checks run on 2026-12-31

In addition to the Lean model audit, the following existing repository checks
were executed on the machine and passed:

```text
cd neuralese-pocket-lab && node tests/ntp_inspector.test.js
  → ntp_inspector: 15/15 crypto vectors + Android hardening + claim scope OK
cd neuralese-pocket-lab && node tests/academy_assets.test.js
  → academy_assets: 7/7 mirror files, 8 manifest entries, ... OK
cd neuralese-sdk && PYTHONPATH=python python3 tests/test_ntp04_x25519_conformance.py
  → x25519_rfc7748_exact true; ntp04 Rust/Python epoch0 seq1 byte-exact true;
    live HTTP handshake, low-order reject, replay/tamper/reflection/epoch rotate tests true
```

These are **functional/interoperability checks of the existing JavaScript and
Python/Rust test harnesses**, not Lean proofs and not a rerun of LLM/benchmark
experiments. The remaining Rust/Python empirical suites, checkpoint-based
results, C15 erasure probe, and 30-layer relay benchmarks were not rerun here.

## Real repository test runs on 2026-12-31

Besides the Lean models and the PocketLab/SDK checks above, the native Rust
core tests and CLI `verify-all` commands were executed successfully:

| Repository | `cargo test --release --lib` | CLI / notes |
|---|---|---|
| `ads-cft-neuralese` | 2 passed | `adscft-cli verify-all ./artifacts` exit 0 |
| `axiom-latentshark` | 7 passed | `axiom-shark verify-all`, 3 `.pf` proof checks exit 0 |
| `category-topos-neuralese` | 2 passed | `topos-cli verify-all ./artifacts` exit 0 |
| `jko-neuralese` | 3 passed | `jko-cli verify-all ./artifacts` exit 0 |
| `koopman-neuralese` | 2 passed | `koopman-cli verify-all ./artifacts` exit 0 |
| `quantum-fisher-neuralese` | 2 passed | `qfisher-cli verify-all ./artifacts` exit 0 |
| `sheaf-neuralese` | 4 passed | `sheaf-cli verify-all ./artifacts` exit 0 |
| `yang-mills-rg-neuralese` | 2 passed | `ymrg-cli verify-all ./artifacts` exit 0 |
| `universal-cognitive-bus` | 2 passed | `ucb-cli verify-all ./artifacts` exit 0 |
| `holoneuralese` | Python 12 passed; Rust 37.5s build/test exit 0 | 12 tests OK |
| `neuralese-stego-sspj` | Python 5 passed | unittest discover OK |
| `neuralese-pocket-lab` | Node 15/15 crypto vectors + 7/7 academy assets | exit 0 |
| `neuralese-sdk` | Rust `cargo test --release` 42/42 passed | Python `test_ntp04_x25519_conformance.py` exact parity + HTTP interop checks OK |

A full `cargo test --release` (including integration/doc tests) across all Rust
repositories found one real failure in `jepa-neuralese`:
`jepa-bench --test bench` expected 22 tasks but its expected name vector omitted
`T21`. Fixed the test vector locally (working tree already contained other
pre-existing JEPA modifications, so it was not committed by this audit); after
the fix `cargo test --release` passes (bench 2/2, workspace all green).
No other failure was observed in these real-code checks. `jepa-neuralese` Rust
`cargo test --release --lib` exit 0, spectral 4/4, world 15/15,
`jepa-cli verify-all ./artifacts` exit 0, and Python artifact suite 16/16
passed. The real `jko-neuralese/python/full_30layer_latent_cot_benchmark.py` (SmolLM2-135M
30-layer BF16 safetensors, cached locally) was also rerun successfully on
2026-12-31 (26.8 s): direct top-5 100%, COCONUT 75%, JKO 4-particle 100%,
post-SSPJ utility 68.75%, L0→L30 bit accuracy 53.52%/52.34% before/after,
L15→L30 81.25%/52.34%. Generated timing artifacts were restored so the
repository working tree was not changed. The 3-family embedding suite `jko-neuralese/python/pentalogy_3llm_empirical.py`
also ran successfully (exit 0) on cached Qwen2.5-0.5B/GPT-2/SmolLM2-135M
embeddings and native JKO CLI; it reports the 5-layer HoloNeuralese/sheaf/JKO
results on matched token-embedding rows (not end-to-end generation).
The C15/bus benchmark (`universal-cognitive-bus/python/run_neuralesebench_v2_and_split_privacy.py`)
was also rerun successfully (239.6 s, cached GPT-2/Qwen2.5/SmolLM2 embeddings):
blind top1/top5 0.0/0.0, unit Procrustes 0.0/6.25, trained K=3 bus 31.25/68.75,
oracle text 68.75/87.5; split privacy raw L4 inversion 81.25% → scrubbed 0.0%,
raw split L29 top1/top5 68.75/87.5 → scrubbed 68.75/81.25, checkpoint 10.22 MB.
Generated JSON/PNG artifacts were restored so the working tree was not changed.

## Remaining hard gaps after this fix pass

- Full PocketLab 15-vector port to Lean was **not** added: SHA-256/native
  crypto over the Lean kernel evaluator is too slow for `decide +kernel`, and
  the model gate rejects native axioms. The JS suite above is the evidence for
  those 15 vectors; the Lean module covers X25519 and the three frame headers.
- Full SDK NTP v0.2–v0.4 codec/proxy/safetensors/MCP verification remains open.
- Continuous GKSL ODE/RK4, QCRB/QFI, RT entropy, JKO log-entropy/PDE,
  full SO(3) Rodrigues/RG, general O(d) sheaf, EDMD fitting/ridge, and
  learned-bus/LLM empirical claims remain outside the current Lean model.

