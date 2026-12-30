import NeuraleseVerify.Basic

/-!
# Spectral-Subspace Projector Jamming (SSPJ)

Formal core of `neuralese-stego-sspj`: an orthogonal projector `P` onto the
principal semantic subspace `V_∥`, its complementary tail `Q = 1 - P`, and the
SSPJ channel `D_{γ,σ}(h) = P h + γ Q h + σ Q ξ`.  We prove zero principal
distortion, idempotence, orthogonality, Pythagorean energy split, and all-hop
invariance.
-/

namespace Neuralese.SSPJ

/-- A latent vector split into principal (`V_∥`) and tail (`V_⊥`) coordinates. -/
structure V2 where
  par : Rat
  perp : Rat
  deriving DecidableEq, Repr

def dot (u v : V2) : Rat := u.par * v.par + u.perp * v.perp
def normSq (u : V2) : Rat := dot u u

def P (h : V2) : V2 := ⟨h.par, 0⟩
def Q (h : V2) : V2 := ⟨0, h.perp⟩

def add (u v : V2) : V2 := ⟨u.par + v.par, u.perp + v.perp⟩
def smul (c : Rat) (u : V2) : V2 := ⟨c * u.par, c * u.perp⟩

/-- The monotone SSPJ firewall: keep `V_∥`, scale `V_⊥` by `γ`, inject projected noise. -/
def sspj (gamma sigma : Rat) (h xi : V2) : V2 :=
  ⟨h.par, gamma * h.perp + sigma * xi.perp⟩

def sspjFun (gamma sigma : Rat) (xi : V2) (h : V2) : V2 := sspj gamma sigma h xi

theorem P_idem (h : V2) : P (P h) = P h := by rfl
theorem Q_idem (h : V2) : Q (Q h) = Q h := by rfl
theorem P_Q_zero (h : V2) : P (Q h) = ⟨0, 0⟩ := by rfl
theorem Q_P_zero (h : V2) : Q (P h) = ⟨0, 0⟩ := by rfl

theorem P_add (u v : V2) : P (add u v) = add (P u) (P v) := by
  simp [P, add]; grind

theorem P_smul (c : Rat) (u : V2) : P (smul c u) = smul c (P u) := by
  simp [P, smul]

theorem Q_add (u v : V2) : Q (add u v) = add (Q u) (Q v) := by
  simp [Q, add]; grind

theorem Q_smul (c : Rat) (u : V2) : Q (smul c u) = smul c (Q u) := by
  simp [Q, smul]

theorem orth_decomp (h : V2) : h = add (P h) (Q h) := by
  cases h; simp [P, Q, add]; grind

theorem dot_orthogonal (h : V2) : dot (P h) (Q h) = 0 := by
  simp [dot, P, Q]; grind

theorem pythagoras (h : V2) :
    normSq h = normSq (P h) + normSq (Q h) := by
  simp [normSq, dot, P, Q]; grind

theorem projection_contraction (h : V2) :
    normSq (P h) ≤ normSq h := by
  rw [pythagoras h]
  have hq : 0 ≤ normSq (Q h) := by
    simp [normSq, dot, Q]
    have h0 : 0 ≤ h.perp * h.perp := rat_mul_self_nonneg h.perp
    grind
  grind

theorem sspj_principal_invariance (gamma sigma : Rat) (h xi : V2) :
    P (sspj gamma sigma h xi) = P h := by
  simp [P, sspj]

theorem sspj_principal_zero_distortion (gamma sigma : Rat) (h xi : V2) :
    P (sspj gamma sigma h xi) = P (P h) := by
  simp [P, sspj]

theorem sspj_tail_affine (gamma sigma : Rat) (h xi : V2) :
    Q (sspj gamma sigma h xi) = add (smul gamma (Q h)) (smul sigma (Q xi)) := by
  cases h; cases xi; simp [Q, sspj, add, smul]; grind

theorem sspj_kills_tail (h xi : V2) :
    Q (sspj 0 0 h xi) = ⟨0, 0⟩ := by
  cases h; cases xi; simp [Q, sspj]; grind

theorem sspj_annihilates_pure_tail (xi : V2) :
    sspj 0 0 ⟨0, 1⟩ xi = ⟨0, 0⟩ := by
  simp [sspj]; grind

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

theorem sspj_iterate_principal (gamma sigma : Rat) (xi h : V2) (n : Nat) :
    P (iter (sspjFun gamma sigma xi) n h) = P h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [iter, sspjFun]
    rw [sspj_principal_invariance]
    exact ih h

theorem sspj_double_cascade (gamma sigma : Rat) (h xi : V2) :
    P (sspjFun gamma sigma xi (sspjFun gamma sigma xi h)) = P h := by
  simp [sspjFun, sspj_principal_invariance]

theorem sspj_additive (gamma sigma : Rat) (u v xi : V2) :
    add (sspj gamma sigma u xi) (sspj gamma sigma v xi) =
      ⟨u.par + v.par, gamma * (u.perp + v.perp) + 2 * sigma * xi.perp⟩ := by
  cases u; cases v; cases xi
  simp only [sspj, add]
  grind

end Neuralese.SSPJ
