import NeuraleseVerify.Basic

/-!
# Exo-Neuralese — delay-tolerant interplanetary latent bus

Kernel-checked algebraic core for a speculative "alien/space" neuralese protocol:
2-of-3 erasure recovery, single-bit parity detection, one-time-pad involution,
4-node quorum intersection, relativistic causal-cone transitivity, positive
latency monotonicity and fixed 64-byte frame layout.
-/

namespace Neuralese.Exo

/-- 2-of-3 erasure code: `(a, b, a+b)`. -/
def enc3 (a b : Rat) : Fin 3 → Rat :=
  fun i => if i = 0 then a else if i = 1 then b else a + b

theorem recover_01 (a b : Rat) : enc3 a b 0 = a ∧ enc3 a b 1 = b := by
  simp [enc3]

theorem recover_02 (a b : Rat) : enc3 a b 0 = a ∧ enc3 a b 2 - a = b := by
  simp [enc3]; grind

theorem recover_12 (a b : Rat) : enc3 a b 1 = b ∧ enc3 a b 2 - b = a := by
  simp [enc3]; grind

/-- Parity of the four low bits of a nibble. -/
def parity4 (x : Nat) : Nat :=
  ((x % 2) + ((x / 2) % 2) + ((x / 4) % 2) + ((x / 8) % 2)) % 2

def flipBit (x b : Nat) : Nat := Nat.xor x (2^b)

/-- Any single-bit radiation flip changes the parity of a 4-bit word. -/
theorem parity_detects_single_flip :
    (List.range 16).all (fun x => (List.range 4).all (fun b =>
      parity4 (flipBit x b) != parity4 x)) = true := by
  decide +kernel

/-- One-time-pad involution on 4-bit messages: `(m xor k) xor k = m`. -/
theorem otp_involution :
    (List.range 16).all (fun m => (List.range 16).all (fun k =>
      Nat.xor (Nat.xor m k) k == m)) = true := by
  decide +kernel

def popcount4 (x : Nat) : Nat := (x % 2) + ((x / 2) % 2) + ((x / 4) % 2) + ((x / 8) % 2)

/-- Any two quorums of at least 3 out of 4 space nodes intersect. -/
theorem quorum_intersection_4 :
    (List.range 16).all (fun a => (List.range 16).all (fun b =>
      !(popcount4 a >= 3 && popcount4 b >= 3) || Nat.land a b != 0)) = true := by
  decide +kernel

/-- Store-and-forward latency `send + hops * hopDelay`. -/
def delivery (send hops hopDelay : Rat) : Rat := send + hops * hopDelay

theorem latency_monotone (send h1 h2 hopDelay : Rat)
    (hd : 0 ≤ hopDelay) (h : h1 ≤ h2) :
    delivery send h1 hopDelay ≤ delivery send h2 hopDelay := by
  rw [delivery, delivery]
  have hm := Rat.mul_le_mul_of_nonneg_right h hd
  grind

/-- An event in 1+1-dimensional flat spacetime. -/
structure Event where
  t : Rat
  x : Rat
  deriving DecidableEq, Repr

/-- Causal precedence: `a` can signal `b` at speed ≤ 1. -/
def causal (a b : Event) : Prop :=
  b.t - a.t ≥ b.x - a.x ∧ b.t - a.t ≥ -(b.x - a.x) ∧ 0 ≤ b.t - a.t

theorem causal_trans (a b c : Event) (hab : causal a b) (hbc : causal b c) :
    causal a c := by
  simp only [causal] at *
  grind

theorem causal_refl (a : Event) : causal a a := by
  simp [causal] <;> grind

/-- Fixed 64-byte Exo-Neuralese frame decomposition:
magic(4) + version(1) + flags(1) + src(4) + dst(4) + epoch(8) +
payload(24) + parity(6) + tag(12) = 64. -/
theorem exo_frame_size : 4 + 1 + 1 + 4 + 4 + 8 + 24 + 6 + 12 = 64 := by decide


def popcountN (n : Nat) (x : Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc + ((x / 2^i) % 2)) 0

/-- Any two quorums of at least 5 out of 7 nodes (f=2 Byzantine tolerance)
intersect. -/
theorem quorum_intersection_7 :
    (List.range 128).all (fun a => (List.range 128).all (fun b =>
      !(popcountN 7 a >= 5 && popcountN 7 b >= 5) || Nat.land a b != 0)) = true := by
  decide +kernel

def parity8 (x : Nat) : Nat := popcountN 8 x % 2

/-- Any single-bit flip in an 8-bit word changes its parity. -/
theorem parity8_detects_single_flip :
    (List.range 256).all (fun x => (List.range 8).all (fun b =>
      parity8 (Nat.xor x (2^b)) != parity8 x)) = true := by
  decide +kernel

def maj3 (a b c : Nat) : Nat := if a + b + c >= 2 then 1 else 0

/-- Majority-of-3 recovers either bit when any pair agrees. -/
theorem majority_agrees_with_any_pair :
    (List.range 2).all (fun a => (List.range 2).all (fun b => (List.range 2).all (fun c =>
      (!(a == b) || maj3 a b c == a) &&
      (!(a == c) || maj3 a b c == a) &&
      (!(b == c) || maj3 a b c == b)))) = true := by
  decide +kernel

end Neuralese.Exo
