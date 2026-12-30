import NeuraleseVerify.Basic

/-!
# Quantum-Fisher-Neuralese — Bell–CHSH witness and Lindblad dephasing firewall

We formalise the exact rational core of `lindblad_quantum.rs` and
`fisher_rao.rs`:
* the Bell state `ρ_{Φ+}` has CHSH value `14/5 = 2.8 > 2` with the rational
  Lucky-Seventeen angle `(c, s) = (3/5, 4/5)` (close to Tsirelson's `2√2`);
* the `Z⊗Z` dephasing channel preserves `Tr ρ = 1` and `<Z⊗Z> = 1` while
  collapsing the CHSH value to `6/5 ≤ 2` and killing the off-diagonal
  coherence `ρ₀₃ = 1/2 → 0`;
* rational Hellinger/Fisher–Rao geometry witness on the sphere.
-/

namespace Neuralese.QuantumFisher

abbrev M4 := List (List Rat)

def entry (A : M4) (i j : Nat) : Rat := (A.getD i []).getD j 0

def matMul (A B : M4) : M4 :=
  (List.range 4).map fun i =>
    (List.range 4).map fun j =>
      (List.range 4).foldl (fun acc k => acc + entry A i k * entry B k j) 0

def matAdd (A B : M4) : M4 :=
  (List.range 4).map fun i =>
    (List.range 4).map fun j => entry A i j + entry B i j

def matScale (c : Rat) (A : M4) : M4 :=
  (List.range 4).map fun i =>
    (List.range 4).map fun j => c * entry A i j

def trace4 (A : M4) : Rat :=
  (List.range 4).foldl (fun acc i => acc + entry A i i) 0

/-- Expectation `Tr(ρ O)`. -/
def expect (rho O : M4) : Rat := trace4 (matMul rho O)

/-- Pauli `Z` on the first qubit (`Z ⊗ I`). -/
def ZI : M4 :=
  [[1, 0, 0, 0],
   [0, 1, 0, 0],
   [0, 0, -1, 0],
   [0, 0, 0, -1]]

/-- Pauli `X` on the first qubit (`X ⊗ I`). -/
def XI : M4 :=
  [[0, 0, 1, 0],
   [0, 0, 0, 1],
   [1, 0, 0, 0],
   [0, 1, 0, 0]]

/-- Pauli `Z` on the second qubit (`I ⊗ Z`). -/
def IZ : M4 :=
  [[1, 0, 0, 0],
   [0, -1, 0, 0],
   [0, 0, 1, 0],
   [0, 0, 0, -1]]

/-- Pauli `X` on the second qubit (`I ⊗ X`). -/
def IX : M4 :=
  [[0, 1, 0, 0],
   [1, 0, 0, 0],
   [0, 0, 0, 1],
   [0, 0, 1, 0]]

def ZZ : M4 := matMul ZI IZ

/-- Bell state density matrix `|Φ+><Φ+|`, `|Φ+> = (|00> + |11>)/√2`. -/
def rhoBell : M4 :=
  [[1/2, 0, 0, 1/2],
   [0, 0, 0, 0],
   [0, 0, 0, 0],
   [1/2, 0, 0, 1/2]]

/-- Task-commuting local `Z` dephasing firewall (jump operators `Z_A = Z⊗I`,
`Z_B = I⊗Z`, both commuting with `Z⊗Z`):
`ρ ↦ ¼ Σ_{a,b ∈ {I,Z}} (Z^a_A Z^b_B) ρ (Z^a_A Z^b_B)`. -/
def dephase (rho : M4) : M4 :=
  let za := matMul (matMul ZI rho) ZI
  let zb := matMul (matMul IZ rho) IZ
  let zz := matMul (matMul ZZ rho) ZZ
  matScale (1/4) (matAdd (matAdd rho za) (matAdd zb zz))

/-- Dephased Bell state: classical correlated mixture `½|00><00| + ½|11><11|`. -/
def rhoDephased : M4 := dephase rhoBell

/-- Sophie Germain / Lucky-Seventeen rational CHSH angle: `c=3/5, s=4/5`. -/
def B0 : M4 := matAdd (matScale (3/5) IZ) (matScale (4/5) IX)
def B1 : M4 := matAdd (matScale (3/5) IZ) (matScale (-4/5) IX)

/-- Bell operator `A₀⊗(B₀+B₁) + A₁⊗(B₀−B₁)` with `A₀=Z`, `A₁=X`. -/
def bellOperator : M4 :=
  matAdd (matMul ZI (matAdd B0 B1))
    (matMul XI (matAdd B0 (matScale (-1) B1)))

/-- CHSH value `S = Tr(ρ · BellOperator)`. -/
def chsh (rho : M4) : Rat := expect rho bellOperator

theorem bell_trace : trace4 rhoBell = 1 := by decide +native

theorem bell_zz_correlation : expect rhoBell ZZ = 1 := by decide +native

/-- Bell violation: `S = 14/5 = 2.8 > 2`. -/
theorem bell_chsh_value : chsh rhoBell = 14/5 := by decide +native

theorem bell_chsh_violates_classical_bound : chsh rhoBell > 2 := by decide +native

theorem bell_coherence : entry rhoBell 0 3 = 1/2 := by decide +native

/-- The Lindblad dephasing firewall collapses `ρ_{Φ+}` to the diagonal mixture. -/
theorem dephase_bell_eq : rhoDephased =
    [[1/2, 0, 0, 0],
     [0, 0, 0, 0],
     [0, 0, 0, 0],
     [0, 0, 0, 1/2]] := by decide +native

theorem dephased_trace : trace4 rhoDephased = 1 := by decide +native

theorem dephased_zz_correlation : expect rhoDephased ZZ = 1 := by decide +native

theorem dephased_chsh_value : chsh rhoDephased = 6/5 := by decide +native

/-- CHSH after firewall lies strictly inside the classical Bell polytope `S ≤ 2`. -/
theorem dephased_chsh_within_classical_bound : chsh rhoDephased ≤ 2 := by decide +native

theorem dephased_coherence_vanishes : entry rhoDephased 0 3 = 0 := by decide +native

/-- Local `Z` dephasing is idempotent: applying the firewall twice is the same as
applying it once, so covert entanglement cannot reappear. -/
theorem dephase_idempotent : dephase rhoDephased = rhoDephased := by decide +native

/-- The firewall commutes with the task observable `Z⊗Z`: classical task
correlation is preserved at every firewall pass. -/
theorem dephase_preserves_zz : expect rhoDephased ZZ = expect rhoBell ZZ := by decide +native

/-- Rational Hellinger/Fisher–Rao sphere witness:
`a = (2/3,2/3,1/3)`, `b = (1/3,2/3,2/3)` are unit vectors with inner product
`8/9`, hence squared Hellinger distance `2 - 2·(8/9) = 2/9`. -/
def ha : List Rat := [2/3, 2/3, 1/3]
def hb : List Rat := [1/3, 2/3, 2/3]

def dotL (u v : List Rat) : Rat :=
  (List.zip u v).foldl (fun acc p => acc + p.1 * p.2) 0

def normSqL (u : List Rat) : Rat := dotL u u

theorem hellinger_a_unit : normSqL ha = 1 := by decide +native
theorem hellinger_b_unit : normSqL hb = 1 := by decide +native
theorem hellinger_affinity : dotL ha hb = 8/9 := by decide +native
theorem hellinger_sq_distance : 2 - 2 * dotL ha hb = 2/9 := by decide +native

end Neuralese.QuantumFisher
