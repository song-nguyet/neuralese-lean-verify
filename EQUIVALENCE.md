# Implementation ↔ Lean model equivalence status

This document separates three different claims that are often conflated:

1. **Lean theorem about a model** — kernel-checked statement about definitions
   written in Lean (`NeuraleseVerify/*.lean`).
2. **Implementation test** — existing Rust/Python/JavaScript test or CLI/benchmark
   run (see `AUDIT.md`).
3. **Implementation equivalence** — a machine-checked refinement/equivalence
   proof between the actual implementation and the Lean definitions. **None of
   the repositories currently has claim 3.**

## Per-repository fidelity

| Repository | Lean model | Actual implementation | Fidelity / gap to equivalence |
|---|---|---|---|
| `category-topos-neuralese` | `CategoryTopos.lean`: `leqB`, `isSieveB`, `imp`, `neg`, `j`, `sieves`, `subsetB` | Rust `grothendieck_heyting_topos.rs` using `u8` masks over 5 worlds | **Closest to bit-exact** for the finite part: same integer masks, same 5-world closure, no floats. Remaining gap: prove the Rust loop/function output equals the Lean functions (extraction or refinement); Rust floats in the Kan part are outside the model. |
| `neuralese-stego-sspj` | 2-D and `Fin n` rational projector/channel | Python `SSPJFirewallNumpy` with Gram-SVD, float64, cutoff rank, STMS/QIM | Not equivalent: model treats principal/tail coordinates as exact and noise as an abstract parameter; implementation uses eigendecomposition, float arithmetic, random noise and high-dimensional matrices. Real test vectors are empirical evidence only. |
| `axiom-latentshark` | `AxiomShark.lean` certificates over `V2` / `Fin n` | Rust ProofForge `.pf` kernel and parser | Not equivalent: Lean re-proves certificate statements for the Lean SSPJ model; does not connect to Rust De Bruijn kernel/parser or `.pf` execution. |
| `holoneuralese` | `C₄` convolution, split rotations of arbitrary rational lists, abstract associative algebra, and 2-D rational rotations | Python NumPy RFFT/IRFFT arbitrary even `d`; Rust FFT; float values | The list shift is proved invertible, isometric and injective, and agrees exactly with both length-four convolution shifts. Its split index is clipped at the list length; arbitrary cyclic rotations use a reduced index. Arbitrary FFT role vectors and floating-point implementations have not been refined. |
| `sheaf-neuralese` | Scalar triangle cochain complex, explicit Hodge split, 90° holonomy | Rust arbitrary graph, `O(d)` restriction matrices, Jacobi eigensolver, float64, pseudoinverse projections | Not equivalent: scalar `d=1`, 3 vertices, rational exact arithmetic; Rust uses arbitrary dimensions/graphs/floats and numerical rank tolerances. |
| `yang-mills-rg-neuralese` | 3×3 rational matrices, xy-plane rotation, plaquette trace cancellation, pair-sum decimation | Rust `SO(3)` Rodrigues float matrices, lattice gradient flow, 5-octave RG | Not equivalent: Lean uses exact rational algebra and a single-angle rotation; Rust uses float trig maps, iterative flow and full RG algorithm. |
| `quantum-fisher-neuralese` | `Q2 = ℚ[√2]` Bell density matrix, discrete 4-Kraus local-Z dephasing | Rust f64 complex 4×4 density matrices, GKSL ODE integrated by RK4, QFI/SLD/QCRB, Fisher–Rao quadrature | Not equivalent: exact algebraic CHSH values `2√2`/`√2` are matched, but continuous ODE/RK4 and float QFI/natural-gradient code are not modeled. |
| `ads-cft-neuralese` | Rational Lorentz boost, 2×2 Givens, compression arithmetic | Rust f64 `PSU(1,1)` Möbius maps, trigonometric geodesic quadrature, 64-site 4-layer Givens/Haar network | Not equivalent: Lean checks exact algebraic identities for boost/Givens; does not model log/trig entropy, quadrature, or the full 64→4 network. |
| `koopman-neuralese` | Generic pullback linearity, conditional EDMD theorem, two-cell mass/policy | Rust EDMD with Gram matrix, ridge Gaussian elimination, float matrices, 10,000-agent MFG solver | Not equivalent: Lean's `T(Ψx)=Ψ(Fx)` is an assumption; it does not verify the Rust numerical fit, regularization, or mean-field solver. |
| `jko-neuralese` | Quadratic potential `V=kx²/2`, rational proximal map, 2-cell mass, two-outcome Gibbs | Rust float64 grid PDE, `ρ log ρ` free energy, Kramers double-well, ADI, Sinkhorn/Fortet | Not equivalent: only a convex quadratic algebraic slice is in Lean; continuous analysis and numerical solver are absent. |
| `jepa-neuralese` | Exact rational dot product and Cauchy–Schwarz / squared normalized inner-product bound on `Fin n` for every dimension, including zero | Rust f32 Jacobi eigensolver, whitening, CCA over arbitrary dimensions, Lenia/SpringMass/CartPole benchmarks | The bound holds without a positive-norm assumption. Squared correlation equals one exactly for nonzero proportional vectors, including negative multiples. With either norm zero, Lean rational division returns zero. The model also proves scalar least squares through the origin, including exact excess loss and uniqueness for nonzero predictors. Positive scalar ridge regularization gives exact excess loss and a unique coefficient for every predictor; the ridge-shrunk squared correlation is bounded in `[0,1]` for every `λ ≥ 0`, strictly below one for `λ > 0`, zero exactly when covariance is zero, symmetric, sign-invariant in either vector, nonincreasing in positive ridge, bounded by unregularized `corrSq` for `λ ≥ 0`, sign-invariant for both vectors together, and reduces to `corrSq` at `λ = 0`. The Rust spectral algorithm, floating-point errors, centering and whitening implementation, and 20-seed benchmarks are not mechanically refined. |
| `neuralese-sdk` | v0.1 header/MAC arithmetic, v0.2–v0.4 header checks via PocketLab vectors | Rust `ntp2/v02/v03/v04` codecs, SHA-256/HMAC/HKDF/ChaCha20-Poly1305/X25519, HTTP proxy, safetensors, Python wheel | Partial: v0.1 keyed MAC port matches one official vector and tamper test; v0.2–v0.4 crypto/frames and proxy/safetensors are tested in Rust/Python but not proved equivalent in Lean. |
| `neuralese-pocket-lab` | X25519 Nat ladder, RFC vectors; three frame header checks | Pure JavaScript `ntp_inspector.js` crypto/decoder | Partial: X25519 and headers are ported/checked; the other 11 crypto self-test items are verified only by the JS harness, not formally refined. |
| `universal-cognitive-bus` | Double-negation sheafification, two-angle SO(3) norm, 2-D inner product, compression ratio | Rust float MERA/topos/Casimir, NumPy 3-LLM/16-task benchmark, Python split-privacy experiment | Not equivalent: algebraic fragments only; learned adapter training and 30-layer LLM pipeline are not in Lean. |

## Why equivalence is hard here

- Most implementations use **IEEE-754 float/f32/f64**, trig/log/exp, iterative
  numerical algorithms and library BLAS/NumPy. A Lean proof would need either:
  - a formal model of floating point + every library operation (very large), or
  - verified replacement code in Lean/Rust with extraction/refinement.
- Several implementations use **random seeds, training, gradients and neural
  checkpoints**; their results are empirical, not mathematical identities.
- Some algorithms are **nondeterministic/adaptive** (SVD rank cutoff, eigensolver
  tolerance, RK4 steps); equivalence requires fixing all parameters and proving
  numerical error bounds, not just matching one test vector.
- Rust verification tools (Aeneas/Lean backend, Creusot, Kani, Prusti) are not
  installed here and cover only suitable subsets. JavaScript/NumPy/WASM code
  would need transpilation or a verified rewrite.

## Continuous analysis — what would be needed

Current Lean files import only `Std`; they have `Rat`, integers, finite lists
and functions. They do **not** have `ℝ`, `Real.log`, `Real.sin/cos`,
integration, ODEs, probability measures or limits.

To formalize the continuous claims, Mathlib4 is required (a `bump/v4.39.0`
branch exists upstream, but its cache/build is multi-GB and RAM-heavy for this
Android environment; it is not installed in this workspace). A realistic staged
plan is:

1. **Algebraic skeleton first** — already done: exact CHSH in `ℚ[√2]`, Lorentz
   boost polynomial identities, Givens orthogonality, quadratic JKO identity.
2. **Qualitative continuous theorems** — after Mathlib: trace/positivity of the
   GKSL flow, monotonic free energy for the Fokker–Planck equation, log-Sobolev
   / Fisher information inequalities, entropy subadditivity for intervals.
3. **Numerical error theorems** — formalize RK4/Euler/ADI/quadrature error
   bounds or verified numerics; this is a separate large project and cannot
   certify “error < 1e-13” without a float/rounding model.
4. **Equivalence bridge** — only after 2–3 and an implementation verification
   toolchain can one state “Rust/Python code ≡ Lean statement”.

Until then, the honest status is: **Lean proves reduced mathematical models;
real-code tests pass on the tested inputs; full implementation equivalence and
continuous analysis remain open.**
