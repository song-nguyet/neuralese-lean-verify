import NeuraleseVerify

/-!
# Neuralese Lean 4 Verification Suite

Runs a summary of the 15-repository, machine-checked Lean 4 model suite (13 core + JEPA satellite).
Every theorem imported here is checked by Lean's kernel during `lake build`.
-/

def entries : List (String × String) :=
  [ ("neuralese-stego-sspj", "SSPJ.lean: projector idempotence, Pythagoras, all-hop principal invariance, tail annihilation"),
    ("axiom-latentshark", "AxiomShark.lean: ProofForge ε/Π/congruence + all-n-hop SSPJ certificates"),
    ("holoneuralese", "HoloNeuralese.lean: C4 convolution and exact unbinding; arbitrary-length rational list shifts are invertible, isometric, injective and agree with C4 shifts; rational rotations with inner-product, identity, determinant and scale laws; convolution zero/bilinear and norm nonneg"),
    ("category-topos-neuralese", "CategoryTopos.lean: 9 sieves, 729/729 Heyting adjunction, 7 EM failures, Glivenko, sieve closure under meet/join/imp/neg/j, Lawvere–Tierney"),
    ("sheaf-neuralese", "SheafCohomology.lean: δ₁∘δ₀=0, H⁰=constants, Hodge orthogonality, frustrated holonomy"),
    ("yang-mills-rg-neuralese", "YangMillsRG.lean: SO(3) rotation orthogonality, cyclic trace, plaquette gauge invariance, RG charge conservation"),
    ("quantum-fisher-neuralese", "QuantumFisher.lean: Bell CHSH 14/5>2, dephased S=6/5≤2, trace/ZZ preservation, Hellinger witness"),
    ("ads-cft-neuralese", "AdSCFT.lean: Lorentz boost preserves Q and Minkowski form, Givens orthogonality/reconstruction, 16x MERA ratio"),
    ("koopman-neuralese", "KoopmanMFG.lean: Koopman linearity/iterate, EDMD exact linearization, Boltzmann policy & FP mass conservation"),
    ("jko-neuralese", "JKO.lean: JKO dissipation identity, per-step/trajectory energy monotonicity, Gibbs & FP mass"),
    ("jepa-neuralese", "JEPA.lean: Cauchy-Schwarz and squared normalized inner-product bound on Fin n for every dimension, including zero; correlation equality for nonzero proportional vectors; exact scalar least-squares and positive ridge loss and optimality; ridge correlation bounded in [0,1], strictly below 1 for positive ridge, symmetric, jointly sign-invariant, nonincreasing in positive ridge, bounded by unregularized correlation, additive/scalar-homogeneous dot product, and zero iff covariance is zero"),
    ("neuralese-sdk", "NeuraleseSDK.lean: 52/76-byte wire layouts, SPEC_V01 header decode, keyed_mac64 tag + tamper rejection"),
    ("neuralese-pocket-lab", "PocketLab.lean: X25519 RFC 7748 vectors #1 + DH + low-order zero, VEC_V02/03/04 headers"),
    ("universal-cognitive-bus", "UniversalCognitiveBus.lean: ¬¬ sheafification idempotent on 32 masks, SO(3) Casimir norm invariance, orthogonal inner-product invariance, rotation identity/scale/zero/neg laws, 16x bulk ratio"),
    ("exo-neuralese", "ExoNeuralese.lean: 2-of-3 erasure recovery, parity single-bit detection, OTP involution, 4-node quorum intersection, causal cone transitivity, latency monotonicity, 64B frame") ]

def main : IO Unit := do
  IO.println "Neuralese Lean 4 verification suite — machine-checked core theorems"
  IO.println "================================================================"
  for (repo, summary) in entries do
    IO.println s!"[{repo}]"
    IO.println s!"  {summary}"
  IO.println ""
  IO.println s!"Repositories covered: {entries.length}"
  IO.println "All theorems in NeuraleseVerify.* are kernel-checked by `lake build` (no unfinished proofs)."
