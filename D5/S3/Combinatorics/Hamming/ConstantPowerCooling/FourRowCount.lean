/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FourRowCount
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/FourRowCount
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A four-row intersection count distinguishes five biplane supports. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.BiplaneParity

/-! Four-row counts from Research 23, comment 7794270448. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

private def score (a b c d : ℕ) : ℕ :=
  if a &&& b &&& c ≠ 0 ∧ a &&& b &&& d ≠ 0 ∧
      a &&& c &&& d ≠ 0 ∧ b &&& c &&& d ≠ 0 ∧ a &&& b &&& c &&& d = 0
  then 1 else 0

private theorem andLeft (a b c : ℕ) : a &&& (b &&& c) = b &&& (a &&& c) := by
  rw [← Nat.and_assoc, Nat.and_comm a b, Nat.and_assoc]

private theorem swap1 (a b c d : ℕ) : score a b c d = score b a c d := by
  simp only [score, andLeft, Nat.and_comm, and_left_comm, and_comm, and_assoc]

private theorem swap2 (a b c d : ℕ) : score a b c d = score a c b d := by
  simp only [score, andLeft, Nat.and_comm, and_left_comm, and_comm, and_assoc]

private theorem swap3 (a b c d : ℕ) : score a b c d = score a b d c := by
  simp only [score, andLeft, Nat.and_comm, and_left_comm, and_comm, and_assoc]

private def lastSum (a b c : ℕ) (L : List ℕ) : ℕ :=
  if a &&& b &&& c = 0 then 0 else (L.map (score a b c)).sum

private theorem expand (a b c : ℕ) (L : List ℕ) :
    lastSum a b c L = (L.map (score a b c)).sum := by
  unfold lastSum
  split
  · rename_i h
    induction L with
    | nil => rfl
    | cons d ds ih =>
      rw [List.map_cons, List.sum_cons, show score a b c d = 0 by simp [score, h], zero_add]
      exact ih
  · rfl

private def two (a b : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: L => lastSum a b c L + two a b L

private def three (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: L => two a b L + three a L

def fourCount : List ℕ → ℕ
  | [] => 0
  | a :: L => three a L + fourCount L

private theorem two_symm (a b : ℕ) (L : List ℕ) : two a b L = two b a L := by
  induction L with
  | nil => rfl
  | cons c cs ih =>
    rw [two,two,ih,expand,expand, show score a b c = score b a c from funext (swap1 a b c)]

theorem four_perm {L K : List ℕ} (h : L.Perm K) : fourCount L = fourCount K := by
  have p : (∀ a b, two a b L = two a b K) ∧
      (∀ a, three a L = three a K) ∧ fourCount L = fourCount K := by
    induction h with
    | nil => exact ⟨fun _ _ => rfl,fun _ => rfl,rfl⟩
    | cons x h ih =>
      refine ⟨fun a b => ?_, fun a => ?_, ?_⟩
      · rw [two,two,ih.1,expand,expand,(h.map _).sum_eq]
      · rw [three,three,ih.1,ih.2.1]
      · rw [fourCount,fourCount,ih.2.1,ih.2.2]
    | swap x y l =>
      refine ⟨fun a b => ?_, fun a => ?_, ?_⟩
      · simp only [two,expand,List.map_cons,List.sum_cons]
        rw [swap3 a b y x]
        omega
      · simp only [three,two,expand]
        rw [show score a y x = score a x y from funext (swap2 a y x)]
        omega
      · simp only [fourCount,three]
        rw [two_symm y x]
        omega
    | trans _ _ ih jh =>
      exact ⟨fun a b => (ih.1 a b).trans (jh.1 a b),
        fun a => (ih.2.1 a).trans (jh.2.1 a), ih.2.2.trans jh.2.2⟩
  exact p.2.2

private def Moves (σ : Equiv.Perm ℕ) (a b : ℕ) : Prop :=
  ∀ i, b.testBit (σ i) = a.testBit i

private theorem move_and {σ : Equiv.Perm ℕ} {a b c d : ℕ}
    (h : Moves σ a b) (g : Moves σ c d) : Moves σ (a &&& c) (b &&& d) := by
  intro i
  simp only [Nat.testBit_and, h i, g i]

private theorem move_zero {σ : Equiv.Perm ℕ} {a b : ℕ} (h : Moves σ a b) :
    a = 0 ↔ b = 0 := by
  constructor
  · rintro rfl
    apply Nat.eq_of_testBit_eq
    intro j
    obtain ⟨i,rfl⟩ := σ.surjective j
    simpa using h i
  · rintro rfl
    apply Nat.eq_of_testBit_eq
    intro i
    exact (h i).symm.trans (by simp)

theorem four_columns (σ : Equiv.Perm ℕ) (f : ℕ → ℕ)
    (hf : ∀ a i, (f a).testBit (σ i) = a.testBit i) (L : List ℕ) :
    fourCount (L.map f) = fourCount L := by
  have h (a : ℕ) : Moves σ a (f a) := hf a
  have eq (a b c d : ℕ) : score (f a) (f b) (f c) (f d) = score a b c d := by
    have t (x y z : ℕ) := move_and (move_and (h x) (h y)) (h z)
    simp only [score, ne_eq, ← move_zero (t a b c), ← move_zero (t a b d),
      ← move_zero (t a c d), ← move_zero (t b c d), ← move_zero (move_and (t a b c) (h d))]
  have e (a b c : ℕ) (K : List ℕ) :
      lastSum (f a) (f b) (f c) (K.map f) = lastSum a b c K := by
    simp [expand,List.map_map, Function.comp_def,eq]
  have g (a b : ℕ) (K : List ℕ) : two (f a) (f b) (K.map f) = two a b K := by
    induction K with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,two,two,e,ih]
  have j (a : ℕ) (K : List ℕ) : three (f a) (K.map f) = three a K := by
    induction K with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,three,three,g,ih]
  induction L with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,fourCount,fourCount,j,ih]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
-- Kernel reduction enumerates the quadruples of five 56-row matrices.
theorem four_values :
    fourCount supportA = 630 ∧ fourCount supportB = 278 ∧ fourCount supportC = 174 ∧
    fourCount supportD = 342 ∧ fourCount supportE = 234 := by
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor <;> decide +kernel

end CPECCBridge.Biplane
