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

/-- XOR 2-of-3 erasure code over arbitrary natural symbols: `(a, b, a xor b)`.
Unlike `enc3`, this is bitwise and needs no carry or bounded arithmetic. -/
def encXor (a b : Nat) : Fin 3 → Nat :=
  fun i => if i = 0 then a else if i = 1 then b else a ^^^ b

theorem encXor_recover_01 (a b : Nat) :
    encXor a b 0 = a ∧ encXor a b 1 = b := by
  simp [encXor]

theorem encXor_recover_02 (a b : Nat) :
    encXor a b 0 = a ∧ encXor a b 2 ^^^ a = b := by
  simp [encXor]
  rw [Nat.xor_assoc a b a, Nat.xor_comm b a, ← Nat.xor_assoc a a b,
    Nat.xor_self, Nat.zero_xor]

theorem encXor_recover_12 (a b : Nat) :
    encXor a b 1 = b ∧ encXor a b 2 ^^^ b = a := by
  simp [encXor]
  rw [Nat.xor_assoc a b b, Nat.xor_self, Nat.xor_zero]

/-- Parity of the four low bits of a nibble. -/
def parity4 (x : Nat) : Nat :=
  ((x % 2) + ((x / 2) % 2) + ((x / 4) % 2) + ((x / 8) % 2)) % 2

def flipBit (x b : Nat) : Nat := x ^^^ 2^b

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

theorem causal_antisymm (a b : Event) (hab : causal a b) (hba : causal b a) :
    a = b := by
  cases a with
  | mk t0 x0 =>
    cases b with
    | mk t1 x1 =>
      simp only [Event.mk.injEq]
      simp only [causal] at hab hba
      grind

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

/-- General one-time-pad involution for unbounded natural symbols. -/
theorem otp_involution_general (m k : Nat) :
    Nat.xor (Nat.xor m k) k = m := by
  rw [show Nat.xor (Nat.xor m k) k = m ^^^ (k ^^^ k) from Nat.xor_assoc m k k]
  rw [Nat.xor_self, Nat.xor_zero]

/-- Count the indices `i < n` where a Boolean predicate holds. -/
def countQ : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => countQ n f + (if f n then 1 else 0)

theorem countQ_and_or (n : Nat) (f g : Nat → Bool) :
    countQ n (fun i => f i || g i) + countQ n (fun i => f i && g i) =
      countQ n f + countQ n g := by
  induction n with
  | zero => simp [countQ]
  | succ n ih =>
    simp only [countQ]
    by_cases hf : f n = true <;> by_cases hg : g n = true <;>
      simp [hf, hg] <;> omega

theorem countQ_le (n : Nat) (f : Nat → Bool) : countQ n f ≤ n := by
  induction n with
  | zero => simp [countQ]
  | succ n ih =>
    simp only [countQ]
    by_cases hf : f n = true <;> simp [hf] <;> omega

theorem exists_of_countQ_pos (n : Nat) (f : Nat → Bool)
    (h : 0 < countQ n f) : ∃ i, i < n ∧ f i = true := by
  induction n with
  | zero => simp [countQ] at h
  | succ n ih =>
    simp only [countQ] at h
    cases hf : f n with
    | true => exact ⟨n, Nat.lt_succ_self n, hf⟩
    | false =>
      simp [hf] at h
      obtain ⟨i, hi, hfi⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩

/-- General threshold quorum intersection: any two subsets of `{0, ..., n-1}`
with more than `n / 2` members intersect (`n < 2 * t`). -/
theorem quorum_intersection_general (n t : Nat) (f g : Nat → Bool)
    (hf : t ≤ countQ n f) (hg : t ≤ countQ n g) (ht : n < 2 * t) :
    ∃ i, i < n ∧ f i = true ∧ g i = true := by
  have hadd := countQ_and_or n f g
  have hor := countQ_le n (fun i => f i || g i)
  have hpos : 0 < countQ n (fun i => f i && g i) := by omega
  obtain ⟨i, hi, hfg⟩ := exists_of_countQ_pos n (fun i => f i && g i) hpos
  have hboth : f i = true ∧ g i = true := by
    simpa using hfg
  exact ⟨i, hi, hboth.1, hboth.2⟩

/-- Bool parity of the first `w` bits of `x`. -/
def parityW : Nat → Nat → Bool
  | 0, _ => false
  | w + 1, x => Bool.xor (parityW w x) (x.testBit w)

theorem parityW_xor_pow_ge (w x b : Nat) (hwb : w ≤ b) :
    parityW w (x ^^^ 2^b) = parityW w x := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have h : b ≠ w := by omega
    have hle : w ≤ b := by omega
    have hbit : ((x ^^^ 2^b).testBit w) = x.testBit w := by
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      simp [h]
    have ih' := ih hle
    simp only [parityW, ih', hbit]

/-- Flipping any single bit inside the first `w` bits toggles parity, for
arbitrary width `w`, not just 4 or 8 bits. -/
theorem parityW_flip_bit (w x b : Nat) (hb : b < w) :
    parityW w (x ^^^ 2^b) = !(parityW w x) := by
  induction w with
  | zero => omega
  | succ w ih =>
    by_cases h : b = w
    · subst b
      have hlow : parityW w (x ^^^ 2^w) = parityW w x :=
        parityW_xor_pow_ge w x w (Nat.le_refl w)
      have htop : ((x ^^^ 2^w).testBit w) = !(x.testBit w) := by
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
        simp
      simp only [parityW, hlow, htop]
      exact Bool.xor_not (parityW w x) (x.testBit w)
    · have hbw : b < w := by omega
      have htop : ((x ^^^ 2^b).testBit w) = x.testBit w := by
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
        have hne : b ≠ w := by omega
        simp [hne]
      have hih := ih hbw
      simp only [parityW, hih, htop]
      exact Bool.not_xor (parityW w x) (x.testBit w)

def oddB : Nat → Bool
  | 0 => false
  | n + 1 => !oddB n

/-- Radiation model: applying a list of in-range bit flips toggles parity exactly
when the number of flips is odd. -/
theorem parityW_fold_flip (w x : Nat) (bs : List Nat)
    (hall : ∀ b ∈ bs, b < w) :
    parityW w (bs.foldl flipBit x) =
      Bool.xor (parityW w x) (oddB bs.length) := by
  induction bs generalizing x with
  | nil => simp [oddB]
  | cons b bs ih =>
    have hb : b < w := hall b List.mem_cons_self
    have htail : ∀ c ∈ bs, c < w := by
      intro c hc
      exact hall c (List.mem_cons_of_mem _ hc)
    have ih' := ih (x ^^^ 2^b) htail
    change parityW w (List.foldl flipBit (x ^^^ 2^b) bs) =
      Bool.xor (parityW w x) (!oddB bs.length)
    rw [ih']
    change Bool.xor (parityW w (x ^^^ 2^b)) (oddB bs.length) =
      Bool.xor (parityW w x) (!oddB bs.length)
    rw [parityW_flip_bit w x b hb]
    rw [Bool.not_xor, Bool.xor_not]

theorem parityW_odd_flips_detected (w x : Nat) (bs : List Nat)
    (hall : ∀ b ∈ bs, b < w) (hodd : oddB bs.length = true) :
    parityW w (bs.foldl flipBit x) = !(parityW w x) := by
  rw [parityW_fold_flip w x bs hall, hodd]
  rfl

theorem parityW_even_flips_restore (w x : Nat) (bs : List Nat)
    (hall : ∀ b ∈ bs, b < w) (heven : oddB bs.length = false) :
    parityW w (bs.foldl flipBit x) = parityW w x := by
  rw [parityW_fold_flip w x bs hall, heven, Bool.xor_false]

/-- Majority-of-3 is correct for every pair agreement over arbitrary `0/1`
natural bits (symbolic version of the finite lookup theorem). -/
theorem majority_agrees_general (a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    (a = b → maj3 a b c = a) ∧
    (a = c → maj3 a b c = a) ∧
    (b = c → maj3 a b c = b) := by
  constructor
  · intro h; simp [maj3, h]; split <;> omega
  constructor
  · intro h; simp [maj3, h]; split <;> omega
  · intro h; simp [maj3, h]; split <;> omega

/-- Epoch ratchet: accept a newer epoch, otherwise stay at the current epoch. -/
def ratchet (cur received : Nat) : Nat :=
  if cur < received then received else cur

theorem ratchet_ge (cur received : Nat) : cur ≤ ratchet cur received := by
  unfold ratchet
  split <;> omega

theorem ratchet_idempotent (cur received : Nat) :
    ratchet (ratchet cur received) received = ratchet cur received := by
  by_cases h : cur < received <;> simp [ratchet, h]

theorem ratchet_rejects_old (cur received : Nat) (h : received ≤ cur) :
    ratchet cur received = cur := by
  unfold ratchet
  split <;> omega

theorem ratchet_advances (cur received : Nat) (h : cur < received) :
    ratchet cur received = received := by
  unfold ratchet
  simp [h]

/-- Packet replay guard: accept a packet id only if it has never been seen. -/
def admitPacket (seen : List Nat) (id : Nat) : Option (List Nat) :=
  if id ∈ seen then none else some (id :: seen)

theorem admitPacket_replay_rejected (seen : List Nat) (id : Nat) (h : id ∈ seen) :
    admitPacket seen id = none := by
  simp [admitPacket, h]

theorem admitPacket_new_marks_seen (seen : List Nat) (id : Nat) (h : id ∉ seen) :
    ∃ seen', admitPacket seen id = some seen' ∧ id ∈ seen' := by
  refine ⟨id :: seen, ?_, ?_⟩
  · simp [admitPacket, h]
  · exact List.mem_cons_self

theorem admitPacket_new_then_reject (seen : List Nat) (id : Nat) :
    admitPacket (id :: seen) id = none := by
  simp [admitPacket]

theorem admitPacket_preserves_seen (seen : List Nat) (id x : Nat)
    (hid : id ∉ seen) (hx : x ∈ seen) :
    ∃ seen', admitPacket seen id = some seen' ∧ x ∈ seen' := by
  refine ⟨id :: seen, ?_, ?_⟩
  · simp [admitPacket, hid]
  · exact List.mem_cons_of_mem _ hx

theorem admitPacket_new_nodup (seen : List Nat) (id : Nat)
    (hnd : seen.Nodup) (h : id ∉ seen) :
    ∃ seen', admitPacket seen id = some seen' ∧ seen'.Nodup := by
  refine ⟨id :: seen, ?_, ?_⟩
  · simp [admitPacket, h]
  · exact List.nodup_cons.mpr ⟨h, hnd⟩

theorem admitPacket_new_length (seen : List Nat) (id : Nat)
    (h : id ∉ seen) :
    ∃ seen', admitPacket seen id = some seen' ∧ seen'.length = seen.length + 1 := by
  refine ⟨id :: seen, ?_, ?_⟩
  · simp [admitPacket, h]
  · simp

/-- Byte offsets of the nine Exo-Neuralese frame fields. -/
def fieldOffset : Nat → Nat
  | 0 => 0
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 10
  | 5 => 14
  | 6 => 22
  | 7 => 46
  | 8 => 52
  | _ => 64

/-- Byte widths of the nine Exo-Neuralese frame fields. -/
def fieldSize : Nat → Nat
  | 0 => 4
  | 1 => 1
  | 2 => 1
  | 3 => 4
  | 4 => 4
  | 5 => 8
  | 6 => 24
  | 7 => 6
  | 8 => 12
  | _ => 0

/-- Consecutive frame fields are contiguous: each offset plus its size is the
next field's offset. -/
theorem frame_field_offsets_contiguous :
    (List.range 9).all (fun i => fieldOffset i + fieldSize i == fieldOffset (i + 1)) = true := by
  decide +kernel

theorem frame_field_offsets_end : fieldOffset 9 = 64 := by decide

/-- DTN store-and-forward pending queue append. -/
def enqueue (q : List Nat) (p : Nat) : List Nat := q ++ [p]

theorem enqueue_length (q : List Nat) (p : Nat) :
    (enqueue q p).length = q.length + 1 := by
  simp [enqueue]

/-- Custody transfer: remove the head pending packet and prepend it to the
delivered list. -/
def deliverOne : List Nat → List Nat → Option (List Nat × List Nat)
  | [], _ => none
  | p :: rest, delivered => some (rest, p :: delivered)

theorem deliverOne_empty (delivered : List Nat) :
    deliverOne [] delivered = none := rfl

theorem deliverOne_preserves_head (p : Nat) (rest delivered : List Nat) :
    ∃ rest' delivered', deliverOne (p :: rest) delivered = some (rest', delivered') ∧
      p ∈ delivered' := by
  refine ⟨rest, p :: delivered, rfl, ?_⟩
  exact List.mem_cons_self

theorem deliverOne_conserves_total (p : Nat) (rest delivered : List Nat) :
    ∃ rest' delivered', deliverOne (p :: rest) delivered = some (rest', delivered') ∧
      rest'.length + delivered'.length = (p :: rest).length + delivered.length := by
  refine ⟨rest, p :: delivered, rfl, ?_⟩
  simp only [List.length_cons]
  omega

theorem deliverOne_delivered_length (p : Nat) (rest delivered : List Nat) :
    ∃ rest' delivered', deliverOne (p :: rest) delivered = some (rest', delivered') ∧
      delivered'.length = delivered.length + 1 := by
  refine ⟨rest, p :: delivered, rfl, ?_⟩
  simp

/-- Combined epoch ratchet and replay guard over `(epoch, packetId)` pairs. -/
def ingestPacket (curEpoch : Nat) (seen : List (Nat × Nat)) (e id : Nat) :
    Nat × List (Nat × Nat) :=
  (ratchet curEpoch e,
   if (e, id) ∈ seen then seen else (e, id) :: seen)

theorem ingestPacket_epoch_ge (curEpoch : Nat) (seen : List (Nat × Nat))
    (e id : Nat) :
    curEpoch ≤ (ingestPacket curEpoch seen e id).1 := by
  unfold ingestPacket
  exact ratchet_ge curEpoch e

theorem ingestPacket_advances_newer (curEpoch : Nat) (seen : List (Nat × Nat))
    (e id : Nat) (h : curEpoch < e) :
    (ingestPacket curEpoch seen e id).1 = e := by
  unfold ingestPacket
  rw [ratchet_advances curEpoch e h]

theorem ingestPacket_replay_keeps_seen (curEpoch : Nat) (seen : List (Nat × Nat))
    (e id : Nat) (h : (e, id) ∈ seen) :
    (ingestPacket curEpoch seen e id).2 = seen := by
  simp [ingestPacket, h]

theorem ingestPacket_new_marks_pair (curEpoch : Nat) (seen : List (Nat × Nat))
    (e id : Nat) (h : (e, id) ∉ seen) :
    (e, id) ∈ (ingestPacket curEpoch seen e id).2 := by
  simp [ingestPacket, h]

end Neuralese.Exo
