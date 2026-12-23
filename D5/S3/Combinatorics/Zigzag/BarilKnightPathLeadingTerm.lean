/- GID: D5/S3/Combinatorics/Zigzag/BarilKnightPathLeadingTerm
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Zigzag/BarilKnightPathLeadingTerm
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The uniform mean number of moves of a grand zigzag knight bridge has the same leading term at even and odd sizes. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Mean length of grand zigzag knight bridges

This proves Baril, Hassler, Kirgizov and Ramírez's Conjecture 3.1
in *Grand Zigzag Knight’s Paths* (doi:10.54550/ECA2025V5S1R6, §3.3).
Positions are indexed by move count and both initial signs occur in the path space.
The binomial weights of Theorem 3.3 obey a two-step shift with vanishing boundary terms.
A uniform residual bound for an inverse polynomial test gives convergence in both parities.
Theorem 3.4 of the paper establishes the even leading term.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Topology
open Filter Finset

namespace D5.S3.Combinatorics.Zigzag.BarilKnightPathLeadingTerm

variable {n k : ℕ} {s : Bool}

private def evenSlots (k : ℕ) := (k + 1) / 2
private def oddSlots (k : ℕ) := k / 2

private def slot (k : ℕ) : Fin (evenSlots k) ⊕ Fin (oddSlots k) → Fin k
  | .inl i => ⟨2 * i.val, by have := i.isLt; unfold evenSlots at this; omega⟩
  | .inr i => ⟨2 * i.val + 1, by have := i.isLt; unfold oddSlots at this; omega⟩

private noncomputable def slots (k : ℕ) : Fin (evenSlots k) ⊕ Fin (oddSlots k) ≃ Fin k :=
  Equiv.ofBijective (slot k) (by
    constructor
    · intro a b h
      have hv := congrArg Fin.val h
      cases a <;> cases b <;> simp only [slot] at hv
      · congr 1; exact Fin.ext (by omega)
      · omega
      · omega
      · congr 1; exact Fin.ext (by omega)
    · intro i
      have hi := i.isLt
      by_cases h : i.val % 2 = 0
      · exact ⟨.inl ⟨i.val / 2, by unfold evenSlots; omega⟩, Fin.ext (by change 2 * (i.val / 2) = i.val; omega)⟩
      · exact ⟨.inr ⟨i.val / 2, by unfold oddSlots; omega⟩, Fin.ext (by change 2 * (i.val / 2) + 1 = i.val; omega)⟩)

/-- The first Boolean is true for (2, ±1), the second is true for positive y. -/
private abbrev Move := Bool × Bool
private abbrev Word (k : ℕ) := Fin k → Move

private def dx (a : Move) : ℤ := 1 + if a.1 = true then 1 else 0
private def dy (a : Move) : ℤ :=
  if a.2 = true then 2 - (if a.1 = true then 1 else 0)
  else -(2 - (if a.1 = true then 1 else 0))

private def atSign (s : Bool) (i : ℕ) := if i % 2 = 0 then s else !s

private def HasStart (s : Bool) (p : Word k) : Prop :=
  ∀ i : Fin k, (p i).2 = atSign s i.val

private def LiteralStart (s : Bool) (p : Word k) : Prop :=
  (∀ i : Fin k, i.val = 0 → (p i).2 = s) ∧
    ∀ i j : Fin k, j.val = i.val + 1 → (p i).2 ≠ (p j).2

private theorem hasStart_iff (s : Bool) (p : Word k) :
    HasStart s p ↔ LiteralStart s p := by
  constructor
  · intro h
    constructor
    · intro i hi
      simpa [atSign, hi] using h i
    · intro i j hj
      rw [h i, h j]
      have hmod : j.val % 2 = 0 ↔ i.val % 2 ≠ 0 := by omega
      simp only [atSign, hmod]
      by_cases hi : i.val % 2 = 0 <;> cases s <;> simp [hi]
  · rintro ⟨first, next⟩ i
    suffices ∀ a (ha : a < k), (p ⟨a, ha⟩).2 = atSign s a by exact this i.val i.isLt
    intro a
    induction a with
    | zero => intro ha; exact first ⟨0, ha⟩ rfl
    | succ a ih =>
      intro ha
      have ha' : a < k := by omega
      have h := next ⟨a, ha'⟩ ⟨a+1, ha⟩ rfl
      rw [ih ha'] at h
      have hm : (a+1) % 2 = 0 ↔ a % 2 ≠ 0 := by omega
      simp only [atSign, hm]
      change atSign s a ≠ (p ⟨a+1, ha⟩).2 at h
      unfold atSign at h
      by_cases he : a % 2 = 0 <;> cases s <;> simpa [he] using h.symm

private abbrev Selections (k : ℕ) := Finset (Fin (evenSlots k)) × Finset (Fin (oddSlots k))

private noncomputable def word (s : Bool) (c : Selections k) : Word k := fun i =>
  match (slots k).symm i with
  | .inl a => (decide (a ∈ c.1), s)
  | .inr a => (decide (a ∈ c.2), !s)

private noncomputable def selection (p : Word k) : Selections k :=
  (univ.filter (fun i => (p (slots k (.inl i))).1 = true),
   univ.filter (fun i => (p (slots k (.inr i))).1 = true))

@[simp] private theorem word_left (s : Bool) (c : Selections k) (i) :
    word s c (slots k (.inl i)) = (decide (i ∈ c.1), s) := by simp [word]
@[simp] private theorem word_right (s : Bool) (c : Selections k) (i) :
    word s c (slots k (.inr i)) = (decide (i ∈ c.2), !s) := by simp [word]

private theorem word_start (s : Bool) (c : Selections k) : HasStart s (word s c) := by
  intro i
  obtain ⟨i,rfl⟩ := (slots k).surjective i
  cases i with
  | inl j =>
    rw [word_left]
    change s = atSign s (2 * j.val)
    simp [atSign]
  | inr j =>
    rw [word_right]
    change (!s) = atSign s (2 * j.val + 1)
    simp [atSign]

private theorem selection_word (s : Bool) (c : Selections k) : selection (word s c) = c := by
  apply Prod.ext
  · ext i; simp [selection]
  · ext i; simp [selection]

private theorem word_selection (p : Word k) (h : HasStart s p) : word s (selection p) = p := by
  funext i
  obtain ⟨i,rfl⟩ := (slots k).surjective i
  have hs := (word_start s (selection p) (slots k i)).trans (h (slots k i)).symm
  apply Prod.ext
  · cases i <;> simp [selection]
  · exact hs

private def Ends (n : ℕ) (p : Word k) : Prop :=
  (∑ i, dx (p i)) = (n : ℤ) ∧ (∑ i, dy (p i)) = 0

private theorem sum_slots {A : Type} [AddCommMonoid A] (f : Fin k → A) :
    (∑ i, f i) = (∑ a : Fin (evenSlots k), f (slots k (.inl a))) +
      (∑ b : Fin (oddSlots k), f (slots k (.inr b))) := by
  rw [← (slots k).sum_comp f, Fintype.sum_sum_type]

private theorem sum_bits {m : ℕ} (c : Finset (Fin m)) :
    (∑ i : Fin m, if i ∈ c then (1 : ℤ) else 0) = (c.card : ℤ) := by
  simp

private theorem word_ends (s : Bool) (c : Selections k) (n : ℕ) :
    Ends n (word s c) ↔
      k + c.1.card + c.2.card = n ∧
      c.1.card = c.2.card + 2 * (k % 2) := by
  have hsum : evenSlots k + oddSlots k = k := by unfold evenSlots oddSlots; omega
  have hdiff : evenSlots k = oddSlots k + k % 2 := by
    unfold evenSlots oddSlots
    omega
  unfold Ends
  rw [sum_slots, sum_slots (fun i => dy (word s c i))]
  cases s <;>
    simp only [word_left, word_right, dx, dy, decide_eq_true_eq, Bool.not_true,
      Bool.not_false, ite_true, Bool.false_eq_true, ite_false, sum_add_distrib,
      sum_sub_distrib, sum_neg_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, sum_bits] <;> omega

private def Admissible (n k : ℕ) : Prop :=
  k % 2 = n % 2 ∧ n + n % 2 ≤ 2 * k ∧ k + 2 * (n % 2) ≤ n

private def countEven (n k : ℕ) := (n-k)/2 + n%2
private def countOdd (n k : ℕ) := (n-k)/2 - n%2

private theorem arithmetic_iff (n k a b : ℕ) (hbound : a ≤ (k+1)/2) :
    (k + a + b = n ∧ a = b + 2 * (k % 2)) ↔
      Admissible n k ∧ a = countEven n k ∧ b = countOdd n k := by
  unfold Admissible countEven countOdd
  constructor
  · rintro ⟨h, h'⟩
    have hk : k ≤ n := by omega
    have hp : k % 2 = n % 2 := by omega
    have hdiv : (n-k) / 2 = b + k % 2 := by omega
    rw [← hp, hdiv]
    omega
  · rintro ⟨⟨hp, hlow, hupp⟩, ha, hb⟩
    have hk : k ≤ n := by omega
    have hdiv : n % 2 ≤ (n-k)/2 := by omega
    omega

private theorem selection_iff (c : Selections k) :
    (k + c.1.card + c.2.card = n ∧ c.1.card = c.2.card + 2 * (k % 2)) ↔
      Admissible n k ∧ c.1.card = countEven n k ∧ c.2.card = countOdd n k := by
  apply arithmetic_iff
  have hc : c.1.card ≤ evenSlots k := c.1.card_le_univ.trans (le_of_eq (Fintype.card_fin _))
  exact hc

private abbrev Fiber (n k : ℕ) (s : Bool) :=
  {p : Word k // 0 < k ∧ LiteralStart s p ∧ Ends n p}

noncomputable instance fiberFintype (n k : ℕ) (s : Bool) : Fintype (Fiber n k s) :=
  Fintype.ofFinite _

private abbrev Chosen (m a : ℕ) := {c : Finset (Fin m) // c.card = a}

private noncomputable def fiberEquiv (s : Bool) (hk : 0 < k) (ha : Admissible n k) :
    Fiber n k s ≃ Chosen (evenSlots k) (countEven n k) × Chosen (oddSlots k) (countOdd n k) where
  toFun p := by
    have hs := (hasStart_iff s p.val).2 p.property.2.1
    have he : Ends n (word s (selection p.val)) := by rw [word_selection _ hs]; exact p.property.2.2
    have hc := (selection_iff _).1 ((word_ends _ _ _).1 he)
    exact (⟨(selection p.val).1, hc.2.1⟩, ⟨(selection p.val).2, hc.2.2⟩)
  invFun c :=
    ⟨word s (c.1.val,c.2.val), hk, (hasStart_iff _ _).1 (word_start _ _),
      (word_ends _ _ _).2 ((selection_iff _).2 ⟨ha,c.1.property,c.2.property⟩)⟩
  left_inv p := Subtype.ext (word_selection _ ((hasStart_iff _ _).2 p.property.2.1))
  right_inv c := by
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst (selection_word s (c.1.val,c.2.val)))
    · exact Subtype.ext (congrArg Prod.snd (selection_word s (c.1.val,c.2.val)))

private theorem fiber_admissible (p : Fiber n k s) : Admissible n k := by
  have hs := (hasStart_iff _ _).2 p.property.2.1
  have he : Ends n (word s (selection p.val)) := by rw [word_selection _ hs]; exact p.property.2.2
  exact ((selection_iff _).1 ((word_ends _ _ _).1 he)).1

private noncomputable def weight (n k : ℕ) : ℕ := open Classical in
  if 0 < k ∧ Admissible n k then
    (evenSlots k).choose (countEven n k) * (oddSlots k).choose (countOdd n k)
  else 0

private theorem card_fiber (n k : ℕ) (s : Bool) : Fintype.card (Fiber n k s) = weight n k := by
  classical
  by_cases h : 0 < k ∧ Admissible n k
  · rw [weight, ite_eq_left h, Fintype.card_congr (fiberEquiv s h.1 h.2),
      Fintype.card_prod, Fintype.card_finset_len, Fintype.card_finset_len,
      Fintype.card_fin, Fintype.card_fin]
  · rw [weight, ite_eq_right h, Fintype.card_eq_zero_iff]
    exact ⟨fun p => h ⟨p.property.1, fiber_admissible p⟩⟩

private theorem nonempty_size (n : ℕ) (hn : 4 ≤ n) (s : Bool) :
    ∃ k, Nonempty (Fiber n k s) := by
  classical
  let k := n - 2 * (n % 2)
  have hc : 0 < k ∧ Admissible n k := by
    dsimp [k]
    unfold Admissible
    omega
  refine ⟨k, Fintype.card_pos_iff.mp ?_⟩
  rw [card_fiber, weight, ite_eq_left hc]
  apply Nat.mul_pos <;> apply Nat.choose_pos <;>
    simp only [evenSlots, oddSlots, countEven, countOdd, k] <;> omega

/-- The four actual vectors in Definitions 1.1–1.2. -/
def IsKnightStep (v : ℤ × ℤ) : Prop :=
  v = (1, 2) ∨ v = (1, -2) ∨ v = (2, 1) ∨ v = (2, -1)

abbrev KnightStep := {v : ℤ × ℤ // IsKnightStep v}

private def moveVector : Move ≃ KnightStep where
  toFun a := ⟨(dx a, dy a), by
    rcases a with ⟨a, b⟩
    cases a <;> cases b <;> unfold IsKnightStep <;> decide⟩
  invFun v := (decide (v.val.1 = 2), decide (0 < v.val.2))
  left_inv := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> decide
  right_inv := by
    rintro ⟨v, h⟩
    apply Subtype.ext
    rcases h with rfl | rfl | rfl | rfl <;> decide

private def signMatches (s : Bool) (y : ℤ) : Prop :=
  if s then 0 < y else y < 0

private theorem signMatches_dy (s : Bool) (a : Move) :
    (a.2 = s) ↔ signMatches s (dy a) := by
  rcases a with ⟨a, b⟩
  cases s <;> cases a <;> cases b <;> unfold signMatches <;> decide

private theorem opposite_dy (a b : Move) : (a.2 ≠ b.2) ↔ dy a * dy b < 0 := by
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide

private abbrev VectorWord (k : ℕ) := Fin k → KnightStep

def IsBridge (n : ℕ) (p : VectorWord k) : Prop :=
  (∀ i j : Fin k, j.val = i.val + 1 → (p i).val.2 * (p j).val.2 < 0) ∧
  (∑ i, (p i).val.1) = (n : ℤ) ∧
  (∑ i, (p i).val.2) = 0

private abbrev VectorFiber (n k : ℕ) (s : Bool) :=
  {p : VectorWord k //
    0 < k ∧
    (∀ i : Fin k, i.val = 0 → signMatches s (p i).val.2) ∧
    IsBridge n p}

private def vectorFiberEquiv (n k : ℕ) (s : Bool) : Fiber n k s ≃ VectorFiber n k s := by
  apply Equiv.subtypeEquiv (Equiv.piCongrRight (fun _ => moveVector))
  intro p
  change (0 < k ∧ LiteralStart s p ∧ Ends n p) ↔
    (0 < k ∧ (∀ i : Fin k, i.val = 0 → signMatches s (dy (p i))) ∧
      (∀ i j : Fin k, j.val = i.val + 1 → dy (p i) * dy (p j) < 0) ∧ Ends n p)
  simp only [LiteralStart, signMatches_dy, opposite_dy, and_assoc]

noncomputable instance (n k : ℕ) (s : Bool) : Fintype (VectorFiber n k s) :=
  Fintype.ofEquiv _ (vectorFiberEquiv n k s)

private theorem vector_card (n k : ℕ) (s : Bool) :
    Fintype.card (VectorFiber n k s) = weight n k :=
  (Fintype.card_congr (vectorFiberEquiv n k s).symm).trans (card_fiber n k s)
/-- The forward coefficient multiplied by the fourth power of the horizontal size. -/
private def shiftForwardRaw (n k : ℕ) : ℝ :=
  (((k : ℝ) + 2)^2 - ((n % 2 : ℕ) : ℝ)^2) *
    (((n : ℝ) - k)^2 - 4 * ((n % 2 : ℕ) : ℝ)^2)

/-- The backward coefficient multiplied by the fourth power of the horizontal size. -/
private def shiftBackwardRaw (n k : ℕ) : ℝ :=
  ((2 * (k : ℝ) - n)^2 - ((n % 2 : ℕ) : ℝ)^2) *
    ((2 * (k : ℝ) - n - 2)^2 - ((n % 2 : ℕ) : ℝ)^2)

private theorem choose_step (a c : ℕ) (hc : c ≤ a) :
    (a.choose (c + 1) : ℝ) * ((a : ℝ) + 1) * ((c : ℝ) + 1) =
      ((a + 1).choose c : ℝ) * ((a : ℝ) + 1 - c) * ((a : ℝ) - c) := by
  have h₁ := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_succ_right_eq a c)
  have h₂ := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_mul_succ_eq a c)
  push_cast [Nat.cast_sub hc] at h₁
  push_cast [Nat.cast_sub (by omega : c ≤ a + 1)] at h₂
  calc
    _ = ((a.choose (c + 1) : ℝ) * ((c : ℝ) + 1)) * ((a : ℝ) + 1) := by ring
    _ = ((a.choose c : ℝ) * ((a : ℝ) + 1)) * ((a : ℝ) - c) := by rw [h₁]; ring
    _ = _ := by rw [h₂]

/-- Cross-multiplied binomial recurrence at two adjacent feasible step counts. -/
private theorem weight_shift_adjacent (n k : ℕ) (hn : 4 ≤ n)
    (hk : Admissible n k) (hk' : Admissible n (k + 2)) :
    (weight n k : ℝ) * shiftForwardRaw n k =
      (weight n (k + 2) : ℝ) * shiftBackwardRaw n (k + 2) := by
  classical
  let a := evenSlots k
  let b := oddSlots k
  let c := countEven n (k + 2)
  let d := countOdd n (k + 2)
  have ⟨hp, hlo, hhi⟩ := hk
  have ⟨_, _, hhi'⟩ := hk'
  have hpa : 0 < k := by omega
  have hc : c + 1 ≤ a := by
    dsimp [c, a, countEven, evenSlots]
    omega
  have hd : d + 1 ≤ b := by
    dsimp [d, b, countOdd, oddSlots]
    omega
  have heven : evenSlots (k + 2) = a + 1 := by dsimp [a, evenSlots]; omega
  have hodd : oddSlots (k + 2) = b + 1 := by dsimp [b, oddSlots]; omega
  have hce : countEven n k = c + 1 := by dsimp [c, countEven]; omega
  have hco : countOdd n k = d + 1 := by dsimp [d, countOdd]; omega
  have ha₂ : (2 * (a : ℝ)) = (k : ℝ) + (n % 2 : ℕ) := by
    exact_mod_cast (show 2 * a = k + n % 2 by dsimp [a, evenSlots]; omega)
  have hb₂ : 2 * (b : ℝ) + (n % 2 : ℕ) = (k : ℝ) := by
    exact_mod_cast (show 2 * b + n % 2 = k by dsimp [b, oddSlots]; omega)
  have hc₂ : 2 * ((c : ℝ) + 1) + k = (n : ℝ) + 2 * (n % 2 : ℕ) := by
    exact_mod_cast (show 2 * (c + 1) + k = n + 2 * (n % 2)
      by dsimp [c, countEven]; omega)
  have hd₂ : 2 * ((d : ℝ) + 1) + k + 2 * (n % 2 : ℕ) = (n : ℝ) := by
    exact_mod_cast (show 2 * (d + 1) + k + 2 * (n % 2) = n
      by dsimp [d, countOdd]; omega)
  have hforward : shiftForwardRaw n k =
      16 * (((a : ℝ) + 1) * ((b : ℝ) + 1) * ((c : ℝ) + 1) * ((d : ℝ) + 1)) := by
    unfold shiftForwardRaw
    rw [show ((k : ℝ) + 2)^2 - ((n % 2 : ℕ) : ℝ)^2 =
        ((k : ℝ) + 2 + (n % 2 : ℕ)) * ((k : ℝ) + 2 - (n % 2 : ℕ)) by ring,
      show ((n : ℝ) - k)^2 - 4 * ((n % 2 : ℕ) : ℝ)^2 =
        ((n : ℝ) - k + 2 * (n % 2 : ℕ)) * ((n : ℝ) - k - 2 * (n % 2 : ℕ)) by ring,
      show (k : ℝ) + 2 + (n % 2 : ℕ) = 2 * ((a : ℝ) + 1) by linarith,
      show (k : ℝ) + 2 - (n % 2 : ℕ) = 2 * ((b : ℝ) + 1) by linarith,
      show (n : ℝ) - k + 2 * (n % 2 : ℕ) = 2 * ((c : ℝ) + 1) by linarith,
      show (n : ℝ) - k - 2 * (n % 2 : ℕ) = 2 * ((d : ℝ) + 1) by linarith]
    ring
  have hbackward : shiftBackwardRaw n (k + 2) =
      16 * (((a : ℝ) + 1 - c) * ((a : ℝ) - c) *
            ((b : ℝ) + 1 - d) * ((b : ℝ) - d)) := by
    unfold shiftBackwardRaw
    push_cast
    let t : ℝ := 2 * ((k : ℝ) + 2) - n
    let e : ℝ := (n % 2 : ℕ)
    change (t^2 - e^2) * ((t - 2)^2 - e^2) = _
    rw [show t^2 - e^2 = (t - e) * (t + e) by ring,
      show (t - 2)^2 - e^2 = (t - 2 - e) * (t - 2 + e) by ring,
      show t - e = 2 * ((a : ℝ) + 1 - c) by dsimp [t, e]; linarith,
      show t + e = 2 * ((b : ℝ) + 1 - d) by dsimp [t, e]; linarith,
      show t - 2 - e = 2 * ((a : ℝ) - c) by dsimp [t, e]; linarith,
      show t - 2 + e = 2 * ((b : ℝ) - d) by dsimp [t, e]; linarith]
    ring
  rw [weight, ite_eq_left ⟨hpa, hk⟩, weight, ite_eq_left ⟨by omega, hk'⟩,
    hce, hco, heven, hodd, hforward, hbackward]
  change ((a.choose (c + 1) * b.choose (d + 1) : ℕ) : ℝ) * _ =
    (((a + 1).choose c * (b + 1).choose d : ℕ) : ℝ) * _
  push_cast
  calc
    _ = 16 * (((a.choose (c + 1) : ℝ) * ((a : ℝ) + 1) * ((c : ℝ) + 1)) *
              ((b.choose (d + 1) : ℝ) * ((b : ℝ) + 1) * ((d : ℝ) + 1))) := by ring
    _ = _ := by rw [choose_step a c (by omega), choose_step b d (by omega)]; ring

private theorem shiftForwardRaw_upper (n k : ℕ) (hk : Admissible n k)
    (hnext : ¬ Admissible n (k + 2)) : shiftForwardRaw n k = 0 := by
  have h : k + 2 * (n % 2) = n := by simp only [Admissible] at hk hnext; omega
  have hr : (k : ℝ) + 2 * (n % 2 : ℕ) = (n : ℝ) := by exact_mod_cast h
  unfold shiftForwardRaw
  rw [show (n : ℝ) - k = 2 * (n % 2 : ℕ) by linarith]
  ring

private theorem shiftBackwardRaw_lower (n k : ℕ) (hk : Admissible n k)
    (hprev : ¬ Admissible n (k - 2)) : shiftBackwardRaw n k = 0 := by
  have h : 2 * k = n + n % 2 ∨ 2 * k = n + n % 2 + 2 := by
    simp only [Admissible] at hk hprev
    omega
  rcases h with h | h
  · have hr : 2 * (k : ℝ) = (n : ℝ) + (n % 2 : ℕ) := by exact_mod_cast h
    unfold shiftBackwardRaw
    rw [show 2 * (k : ℝ) - n = (n % 2 : ℕ) by linarith]
    ring
  · have hr : 2 * (k : ℝ) = (n : ℝ) + (n % 2 : ℕ) + 2 := by exact_mod_cast h
    unfold shiftBackwardRaw
    rw [show 2 * (k : ℝ) - n - 2 = (n % 2 : ℕ) by linarith]
    ring

private theorem weight_zero_of_not_admissible (n k : ℕ) (h : ¬ Admissible n k) :
    weight n k = 0 := by
  classical
  rw [weight, ite_eq_right (fun hk => h hk.2)]

/-- Endpoint vanishing extends the recurrence to every natural step index. -/
private theorem weight_shift (n k : ℕ) (hn : 4 ≤ n) :
    (weight n k : ℝ) * shiftForwardRaw n k =
      (weight n (k + 2) : ℝ) * shiftBackwardRaw n (k + 2) := by
  by_cases hk : Admissible n k
  · by_cases hnext : Admissible n (k + 2)
    · exact weight_shift_adjacent n k hn hk hnext
    · simp [shiftForwardRaw_upper n k hk hnext, weight_zero_of_not_admissible _ _ hnext]
  · rw [weight_zero_of_not_admissible _ _ hk, Nat.cast_zero, zero_mul]
    by_cases hnext : Admissible n (k + 2)
    · have hprev : ¬ Admissible n (k + 2 - 2) := by simpa using hk
      rw [shiftBackwardRaw_lower n (k + 2) hnext hprev, mul_zero]
    · simp [weight_zero_of_not_admissible _ _ hnext]

/-- Sum the two-step shift over all possible step counts. -/
private theorem sum_weight_shift (n : ℕ) (hn : 4 ≤ n) (f : ℕ → ℝ) :
    (∑ k ∈ range (n + 1), (weight n k : ℝ) * shiftBackwardRaw n k * f k) =
      ∑ k ∈ range (n + 1), (weight n k : ℝ) * shiftForwardRaw n k * f (k + 2) := by
  let g (k : ℕ) : ℝ := (weight n k : ℝ) * shiftBackwardRaw n k * f k
  have hout (k : ℕ) (hk : n < k ∨ k < 2) : g k = 0 := by
    have hw : weight n k = 0 := weight_zero_of_not_admissible n k (by
      simp only [Admissible]
      omega)
    simp [g, hw]
  calc
    ∑ k ∈ range (n + 1), g k = ∑ k ∈ range (n + 1 + 2), g k := by
      rw [sum_range_succ g (n + 1 + 1), sum_range_succ g (n + 1),
        hout (n + 1) (Or.inl (by omega)), hout (n + 1 + 1) (Or.inl (by omega))]
      simp
    _ = ∑ k ∈ range (n + 1), g (k + 2) := by
      rw [sum_range_succ' g (n + 1 + 1), sum_range_succ' (fun k => g (k + 1)) (n + 1),
        hout 0 (Or.inr (by decide)), hout (0 + 1) (Or.inr (by decide))]
      simp [Nat.add_assoc]
    _ = _ := by simp only [g, ← weight_shift n _ hn]

/-- The fixed-length path space with both initial signs and the accepted endpoint condition. -/
abbrev StepPath (n k : ℕ) := {p : VectorWord k // IsBridge n p}

noncomputable instance (n k : ℕ) : Fintype (StepPath n k) := by
  letI : Finite KnightStep := Finite.of_equiv Move moveVector
  exact Fintype.ofFinite _

private theorem stepPath_length_bounds (n k : ℕ) (p : StepPath n k) : k ≤ n ∧ n ≤ 2 * k := by
  have hstep (i : Fin k) : (1 : ℤ) ≤ (p.val i).val.1 ∧ (p.val i).val.1 ≤ 2 := by
    rcases (p.val i).property with h | h | h | h <;> rw [h] <;> decide
  have hlo := sum_le_sum (s := univ) (fun i _ => (hstep i).1)
  have hhi := sum_le_sum (s := univ) (fun i _ => (hstep i).2)
  rw [p.property.2.1] at hlo hhi
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hlo hhi
  omega

private noncomputable def bothSignsEquiv (n k : ℕ) (hk : 0 < k) :
    VectorFiber n k true ⊕ VectorFiber n k false ≃ StepPath n k := by
  let first : Fin k := ⟨0, hk⟩
  let forget : VectorFiber n k true ⊕ VectorFiber n k false → StepPath n k :=
    Sum.elim (fun p => ⟨p.val, p.property.2.2⟩) (fun p => ⟨p.val, p.property.2.2⟩)
  have disjoint (p : VectorFiber n k true) (q : VectorFiber n k false)
      (h : p.val = q.val) : False := by
    have hp := p.property.2.1 first rfl
    have hq := q.property.2.1 first rfl
    rw [h] at hp
    simp only [signMatches, ite_true, Bool.false_eq_true, ite_false] at hp hq
    omega
  refine Equiv.ofBijective forget ⟨?_, ?_⟩
  · intro p q heq
    have hval := congrArg (fun r : StepPath n k => r.val) heq
    cases p with
    | inl p =>
      cases q with
      | inl q => exact congrArg Sum.inl (Subtype.ext hval)
      | inr q => exact (disjoint p q hval).elim
    | inr p =>
      cases q with
      | inl q => exact (disjoint q p hval.symm).elim
      | inr q => exact congrArg Sum.inr (Subtype.ext hval)
  · intro p
    let y := (p.val first).val.2
    have hy : y ≠ 0 := by
      rcases (p.val first).property with h | h | h | h <;> dsimp [y] <;> rw [h] <;> decide
    by_cases h : 0 < y
    · refine ⟨Sum.inl ⟨p.val, hk, ?_, p.property⟩, rfl⟩
      intro i hi
      have hif : i = first := Fin.ext hi
      subst i
      exact h
    · refine ⟨Sum.inr ⟨p.val, hk, ?_, p.property⟩, rfl⟩
      intro i hi
      have hif : i = first := Fin.ext hi
      subst i
      change y < 0
      omega

/-- Both initial signs contribute one copy of the accepted count at every length. -/
private theorem stepPath_card (n k : ℕ) (hn : 4 ≤ n) :
    Fintype.card (StepPath n k) = 2 * weight n k := by
  by_cases hk : 0 < k
  · rw [← Fintype.card_congr (bothSignsEquiv n k hk), Fintype.card_sum,
      vector_card, vector_card, two_mul]
  · have hw : weight n k = 0 := weight_zero_of_not_admissible n k (by
      simp only [Admissible]
      omega)
    rw [hw, mul_zero, Fintype.card_eq_zero_iff]
    exact ⟨fun p => by have := (stepPath_length_bounds n k p).2; omega⟩

/-- Each literal path occurs once, indexed by its number of moves. -/
abbrev Path (n : ℕ) := Σ k : Fin (n + 1), StepPath n k.val

/-- Uniform expectation of a real-valued test of the step count. -/
noncomputable def stepExpectation (n : ℕ) (g : ℕ → ℝ) : ℝ :=
  (∑ p : Path n, g p.1.val) / Fintype.card (Path n)

private theorem path_card_pos (n : ℕ) (hn : 4 ≤ n) : 0 < Fintype.card (Path n) := by
  obtain ⟨k, ⟨p⟩⟩ := nonempty_size n hn true
  let p := vectorFiberEquiv n k true p
  let q : StepPath n k := ⟨p.val, p.property.2.2⟩
  exact Fintype.card_pos_iff.mpr ⟨⟨⟨k, Nat.lt_succ_of_le (stepPath_length_bounds n k q).1⟩, q⟩⟩

private theorem stepExpectation_eq_weights (n : ℕ) (hn : 4 ≤ n) (g : ℕ → ℝ) :
    stepExpectation n g =
      (∑ k ∈ range (n + 1), (weight n k : ℝ) * g k) /
        (∑ k ∈ range (n + 1), (weight n k : ℝ)) := by
  classical
  unfold stepExpectation
  rw [Fintype.sum_sigma, Fintype.card_sigma]
  simp only [sum_const, card_univ, nsmul_eq_mul, stepPath_card n _ hn]
  push_cast
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k => (weight n k : ℝ) * g k),
    Fin.sum_univ_eq_sum_range (fun k => (weight n k : ℝ))]
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Normalized step count at size `n`. -/
private noncomputable def stepRatio (n k : ℕ) : ℝ := (k : ℝ) / n

/-- Forward coefficient for the parity `e` and reciprocal size `h`. -/
private def shiftForward (e h x : ℝ) : ℝ :=
  ((x + 2 * h)^2 - e^2 * h^2) * ((1 - x)^2 - 4 * e^2 * h^2)

/-- Backward coefficient for the parity `e` and reciprocal size `h`. -/
private def shiftBackward (e h x : ℝ) : ℝ :=
  ((2 * x - 1)^2 - e^2 * h^2) * ((2 * x - 1 - 2 * h)^2 - e^2 * h^2)

private theorem shiftForward_scale (n k : ℕ) (hn : n ≠ 0) :
    shiftForward (n % 2 : ℕ) (1 / n) (stepRatio n k) =
      shiftForwardRaw n k / (n : ℝ)^4 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold shiftForward shiftForwardRaw stepRatio
  field_simp

private theorem shiftBackward_scale (n k : ℕ) (hn : n ≠ 0) :
    shiftBackward (n % 2 : ℕ) (1 / n) (stepRatio n k) =
      shiftBackwardRaw n k / (n : ℝ)^4 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold shiftBackward shiftBackwardRaw stepRatio
  field_simp

/-- Exact finite expectation identity for all real tests of the normalized step count. -/
private theorem expectation_weight_shift (n : ℕ) (hn : 4 ≤ n) (f : ℝ → ℝ) :
    let e : ℝ := (n % 2 : ℕ)
    let h : ℝ := 1 / n
    stepExpectation n (fun k =>
      shiftBackward e h (stepRatio n k) * f (stepRatio n k) -
      shiftForward e h (stepRatio n k) * f (stepRatio n k + 2 * h)) = 0 := by
  dsimp only
  have hn₀ : n ≠ 0 := by omega
  have hshift (k : ℕ) : stepRatio n k + 2 * (1 / (n : ℝ)) = stepRatio n (k + 2) := by
    simp [stepRatio, div_eq_mul_inv, add_mul]
  rw [stepExpectation_eq_weights n hn]
  simp only [shiftForward_scale n _ hn₀, shiftBackward_scale n _ hn₀, hshift, mul_sub]
  rw [sum_sub_distrib]
  have cancel (a b c d : ℝ) : a * (b / c * d) = a * b * d * c⁻¹ := by rw [div_eq_mul_inv]; ring
  simp only [cancel, ← sum_mul, sum_weight_shift n hn (fun k => f (stepRatio n k)),
    sub_self, zero_div]

private theorem stepExpectation_ratio (n : ℕ) :
    stepExpectation n (stepRatio n) = stepExpectation n (fun k => (k : ℝ)) / n := by
  simp only [stepExpectation, stepRatio, div_eq_mul_inv, ← sum_mul]
  ring
private noncomputable def alpha : ℝ := (1 + Real.sqrt 5) / (2 * Real.sqrt 5)

private noncomputable def D (x : ℝ) : ℝ :=
  5 * (x - 1 + alpha) * (3 * x^2 - 3 * x + 1)

private theorem alpha_bounds : 7/10 ≤ alpha ∧ alpha ≤ 1 := by
  have hs : 0 < Real.sqrt (5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hlow : 2 ≤ Real.sqrt (5 : ℝ) := by nlinarith
  have hhigh : Real.sqrt (5 : ℝ) ≤ 5/2 := by nlinarith
  unfold alpha
  constructor
  · apply (le_div_iff₀ (by positivity)).2
    linarith
  · apply (div_le_iff₀ (by positivity)).2
    linarith

private theorem alpha_quad : 5 * alpha^2 - 5 * alpha + 1 = 0 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hp : 0 < Real.sqrt (5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  unfold alpha
  field_simp
  nlinarith

private theorem factorization (x : ℝ) :
    (2*x-1)^4 - x^2*(1-x)^2 = (x-alpha)*D x := by
  unfold D
  linear_combination (3*x^2 - 3*x + 1) * alpha_quad

private theorem D_lower (x : ℝ) (hx : 1/2 ≤ x) : 1/4 ≤ D x := by
  have h1 : 1/5 ≤ x - 1 + alpha := by linarith [alpha_bounds.1]
  have h2 : 1/4 ≤ 3*x^2 - 3*x + 1 := by nlinarith [sq_nonneg (x-1/2)]
  unfold D
  calc
    (1/4 : ℝ) = 5 * (1/5) * (1/4) := by norm_num
    _ ≤ 5 * (x-1+alpha) * (3*x^2-3*x+1) := by gcongr

private theorem abs_product_diff (a b c d : ℝ) :
    |a*b-c*d| ≤ |a-c| * |b| + |c| * |b-d| := by
  calc
    |a*b-c*d| = |(a-c)*b+c*(b-d)| := by ring_nf
    _ ≤ |(a-c)*b| + |c*(b-d)| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_mul]

private theorem square_abs_le_one {y : ℝ} (hy : |y| ≤ 1) : |y^2| ≤ 1 := by
  rw [abs_pow]
  nlinarith [abs_nonneg y]

private theorem A_error (h e x : ℝ) (hh : 0 ≤ h) (hh' : h ≤ 1/4)
    (he : 0 ≤ e) (he' : e ≤ 1) (hx : 1/2 ≤ x) (hx' : x ≤ 1) :
    |shiftForward e h x - x^2*(1-x)^2| ≤ 6*h := by
  have he2 : e^2 ≤ 1 := by nlinarith
  have heh : e^2*h^2 ≤ h^2 := by
    calc e^2*h^2 ≤ 1*h^2 := by gcongr
         _ = h^2 := one_mul _
  have hsq : h^2 ≤ h/4 := by nlinarith
  have hxmul : x*h ≤ h := by nlinarith [mul_nonneg (sub_nonneg.mpr hx') hh]
  have ha : |((x+2*h)^2-e^2*h^2)-x^2| ≤ 5*h := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg e, sq_nonneg h, mul_nonneg (sq_nonneg e) (sq_nonneg h),
      mul_nonneg (show 0 ≤ x by linarith) hh]
  have hb : |((1-x)^2-4*e^2*h^2)-(1-x)^2| ≤ h := by
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg (sq_nonneg e) (sq_nonneg h)]
  have hc : |x^2| ≤ 1 := square_abs_le_one (abs_le.mpr (by constructor <;> linarith))
  have hd : |(1-x)^2-4*e^2*h^2| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (1-x), mul_nonneg (sq_nonneg e) (sq_nonneg h)]
  unfold shiftForward
  calc
    _ ≤ |((x+2*h)^2-e^2*h^2)-x^2| * |(1-x)^2-4*e^2*h^2| +
        |x^2| * |((1-x)^2-4*e^2*h^2)-(1-x)^2| := abs_product_diff _ _ _ _
    _ ≤ (5*h)*1 + 1*h := by gcongr
    _ = 6*h := by ring

private theorem B_error (h e x : ℝ) (hh : 0 ≤ h) (hh' : h ≤ 1/4)
    (he : 0 ≤ e) (he' : e ≤ 1) (hx : 1/2 ≤ x) (hx' : x ≤ 1) :
    |shiftBackward e h x - (2*x-1)^4| ≤ 6*h := by
  have he2 : e^2 ≤ 1 := by nlinarith
  have heh : e^2*h^2 ≤ h^2 := by
    calc e^2*h^2 ≤ 1*h^2 := by gcongr
         _ = h^2 := one_mul _
  have hsq : h^2 ≤ h/4 := by nlinarith
  have hy : 0 ≤ 2*x-1 := by linarith
  have hy' : 2*x-1 ≤ 1 := by linarith
  have hymul : (2*x-1)*h ≤ h := by nlinarith [mul_nonneg (sub_nonneg.mpr hy') hh]
  have ha : |((2*x-1)^2-e^2*h^2)-(2*x-1)^2| ≤ h := by
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg (sq_nonneg e) (sq_nonneg h)]
  have hb : |((2*x-1-2*h)^2-e^2*h^2)-(2*x-1)^2| ≤ 5*h := by
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg hy hh, mul_nonneg (sq_nonneg e) (sq_nonneg h)]
  have hc : |(2*x-1)^2| ≤ 1 := square_abs_le_one (abs_le.mpr (by constructor <;> linarith))
  have hd : |(2*x-1-2*h)^2-e^2*h^2| ≤ 1 := by
    have hz : |2*x-1-2*h| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
    have hz2 := square_abs_le_one hz
    rw [abs_of_nonneg (sq_nonneg _)] at hz2
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (2*x-1-2*h), mul_nonneg (sq_nonneg e) (sq_nonneg h)]
  unfold shiftBackward
  rw [show (2*x-1)^4 = (2*x-1)^2*(2*x-1)^2 by ring]
  calc
    _ ≤ |((2*x-1)^2-e^2*h^2)-(2*x-1)^2| * |(2*x-1-2*h)^2-e^2*h^2| +
        |(2*x-1)^2| * |((2*x-1-2*h)^2-e^2*h^2)-(2*x-1)^2| := abs_product_diff _ _ _ _
    _ ≤ h*1 + 1*(5*h) := by gcongr
    _ = 6*h := by ring

private theorem D_error (h x : ℝ) (hh : 0 ≤ h) (hh' : h ≤ 1/4)
    (hx : 1/2 ≤ x) (hx' : x ≤ 1) : |D (x+2*h) - D x| ≤ 100*h := by
  have ha : |(x+2*h-1+alpha)-(x-1+alpha)| = 2*h := by
    rw [show (x+2*h-1+alpha)-(x-1+alpha) = 2*h by ring, abs_of_nonneg (by positivity)]
  have hb : |3*(x+2*h)^2-3*(x+2*h)+1| ≤ 4 := by
    have hz : x+2*h ≤ 3/2 := by linarith
    have hz' : 1/2 ≤ x+2*h := by linarith
    have hp := mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ x+2*h-1/2 by linarith)
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (x+2*h-1/2)]
  have hc : |x-1+alpha| ≤ 1 := abs_le.mpr (by constructor <;> linarith [alpha_bounds.1, alpha_bounds.2])
  have hd : |(3*(x+2*h)^2-3*(x+2*h)+1)-(3*x^2-3*x+1)| ≤ 9*h := by
    have hh2 : h^2 ≤ h/4 := by nlinarith
    have hxh : x*h ≤ h := by nlinarith [mul_nonneg (sub_nonneg.mpr hx') hh]
    have hxh' : h/2 ≤ x*h := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) hh]
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg h]
  unfold D
  rw [show 5*(x+2*h-1+alpha)*(3*(x+2*h)^2-3*(x+2*h)+1) -
      5*(x-1+alpha)*(3*x^2-3*x+1) =
      5*((x+2*h-1+alpha)*(3*(x+2*h)^2-3*(x+2*h)+1) -
          (x-1+alpha)*(3*x^2-3*x+1)) by ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 5)]
  calc
    _ ≤ 5*(|(x+2*h-1+alpha)-(x-1+alpha)| * |3*(x+2*h)^2-3*(x+2*h)+1| +
          |x-1+alpha| * |(3*(x+2*h)^2-3*(x+2*h)+1)-(3*x^2-3*x+1)|) := by
            gcongr
            exact abs_product_diff _ _ _ _
    _ ≤ 5*((2*h)*4+1*(9*h)) := by rw [ha]; gcongr
    _ ≤ 100*h := by linarith

/-- Uniform pointwise residual for the test function 1/D. -/
private theorem pointwise_estimate (h e x : ℝ) (hh : 0 ≤ h) (hh' : h ≤ 1/4)
    (he : 0 ≤ e) (he' : e ≤ 1) (hx : 1/2 ≤ x) (hx' : x ≤ 1) :
    |shiftBackward e h x / D x - shiftForward e h x / D (x+2*h) - (x-alpha)| ≤ 1648*h := by
  have hd1 := D_lower x hx
  have hd2 := D_lower (x+2*h) (by linarith)
  have hd1p : 0 < D x := by linarith
  have hd2p : 0 < D (x+2*h) := by linarith
  have hdiff : |1/D x - 1/D (x+2*h)| ≤ 1600*h := by
    rw [show 1/D x - 1/D (x+2*h) = (D (x+2*h)-D x)/(D x * D (x+2*h)) by
      field_simp, abs_div, abs_of_nonneg (mul_nonneg hd1p.le hd2p.le)]
    apply (div_le_iff₀ (mul_pos hd1p hd2p)).2
    calc
      _ ≤ 100*h := D_error h x hh hh' hx hx'
      _ = (1600*h)*(1/4* (1/4)) := by ring
      _ ≤ (1600*h)*(D x*D (x+2*h)) := by gcongr
  have hA := A_error h e x hh hh' he he' hx hx'
  have hB := B_error h e x hh hh' he he' hx hx'
  have hA0 : |x^2*(1-x)^2| ≤ 1 := by
    rw [abs_mul]
    have h1 : |x^2| ≤ 1 := square_abs_le_one (abs_le.mpr (by constructor <;> linarith))
    have h2 : |(1-x)^2| ≤ 1 := square_abs_le_one (abs_le.mpr (by constructor <;> linarith))
    simpa using mul_le_mul h1 h2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hb : |(shiftBackward e h x-(2*x-1)^4)/D x| ≤ 24*h := by
    rw [abs_div, abs_of_nonneg hd1p.le]
    apply (div_le_iff₀ hd1p).2
    calc _ ≤ 6*h := hB
         _ = (24*h)*(1/4) := by ring
         _ ≤ (24*h)*D x := by gcongr
  have ha : |(shiftForward e h x-x^2*(1-x)^2)/D (x+2*h)| ≤ 24*h := by
    rw [abs_div, abs_of_nonneg hd2p.le]
    apply (div_le_iff₀ hd2p).2
    calc _ ≤ 6*h := hA
         _ = (24*h)*(1/4) := by ring
         _ ≤ (24*h)*D (x+2*h) := by gcongr
  have hfac : (2*x-1)^4 / D x - x^2*(1-x)^2 / D x = x-alpha := by
    rw [← sub_div, factorization, mul_div_cancel_right₀ _ hd1p.ne']
  have hrewrite : shiftBackward e h x / D x - shiftForward e h x / D (x+2*h) - (x-alpha) =
      (shiftBackward e h x-(2*x-1)^4)/D x - (shiftForward e h x-x^2*(1-x)^2)/D (x+2*h) +
        (x^2*(1-x)^2)*(1/D x-1/D (x+2*h)) := by
    rw [← hfac]
    ring
  rw [hrewrite]
  calc
    _ ≤ |(shiftBackward e h x-(2*x-1)^4)/D x - (shiftForward e h x-x^2*(1-x)^2)/D (x+2*h)| +
        |(x^2*(1-x)^2)*(1/D x-1/D (x+2*h))| := abs_add_le _ _
    _ ≤ (|(shiftBackward e h x-(2*x-1)^4)/D x| + |(shiftForward e h x-x^2*(1-x)^2)/D (x+2*h)|) +
        (|x^2*(1-x)^2| * |1/D x-1/D (x+2*h)|) := by rw [abs_mul]; gcongr; exact abs_sub _ _
    _ ≤ (24*h+24*h)+1*(1600*h) := by gcongr
    _ = 1648*h := by ring
private noncomputable def weightedMean {ι : Type*} (s : Finset ι) (w z : ι → ℝ) : ℝ :=
  (∑ k ∈ s, w k * z k) / (∑ k ∈ s, w k)

/-- The exact finite shift identity, in unnormalized form. -/
private def ShiftIdentity (n : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ,
    ∑ k ∈ s, w k * (shiftBackward (↑(n % 2)) (1 / (n : ℝ)) (stepRatio n k) * f (stepRatio n k) -
      shiftForward (↑(n % 2)) (1 / (n : ℝ)) (stepRatio n k) * f (stepRatio n k + 2 * (1 / (n : ℝ)))) = 0

private theorem weightedMean_error {ι : Type*} (s : Finset ι) (w x r : ι → ℝ) (a C : ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hm : 0 < ∑ k ∈ s, w k)
    (hz : ∑ k ∈ s, w k * r k = 0)
    (hC : ∀ k ∈ s, w k ≠ 0 → |r k - (x k - a)| ≤ C) :
    |weightedMean s w x - a| ≤ C := by
  have hsum : (∑ k ∈ s, w k * (r k - (x k - a))) =
      a * (∑ k ∈ s, w k) - ∑ k ∈ s, w k * x k := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hz, zero_sub]
    ring
  have hmean : weightedMean s w x - a =
      -(∑ k ∈ s, w k * (r k - (x k - a))) / (∑ k ∈ s, w k) := by
    rw [hsum, weightedMean]
    field_simp
    ring
  rw [hmean, abs_div, abs_neg, abs_of_nonneg hm.le]
  apply (div_le_iff₀ hm).2
  calc
    _ ≤ ∑ k ∈ s, |w k * (r k - (x k - a))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ s, w k * C := by
      apply sum_le_sum
      intro k hk
      rw [abs_mul, abs_of_nonneg (hw k hk)]
      by_cases h : w k = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (hC k hk h) (hw k hk)
    _ = C * (∑ k ∈ s, w k) := by rw [← sum_mul, mul_comm]

/-- A single constant works at every admissible size, including both parities. -/
private theorem normalized_estimate (n : ℕ) (hn : 4 ≤ n) (s : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hm : 0 < ∑ k ∈ s, w k)
    (hs : ∀ k ∈ s, w k ≠ 0 → 1/2 ≤ stepRatio n k ∧ stepRatio n k ≤ 1)
    (hshift : ShiftIdentity n s w) :
    |weightedMean s w (stepRatio n) - alpha| ≤ 1648 / (n : ℝ) := by
  have hn' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hh : 0 ≤ 1 / (n : ℝ) := by positivity
  have hh' : 1 / (n : ℝ) ≤ 1/4 := by
    exact one_div_le_one_div_of_le (by norm_num) hn'
  have he : (↑(n % 2) : ℝ) ≤ 1 := by exact_mod_cast (show n % 2 ≤ 1 by omega)
  let r (k : ℕ) :=
    shiftBackward (↑(n % 2)) (1 / (n : ℝ)) (stepRatio n k) / D (stepRatio n k) -
    shiftForward (↑(n % 2)) (1 / (n : ℝ)) (stepRatio n k) /
      D (stepRatio n k + 2 * (1 / (n : ℝ)))
  have hr : ∑ k ∈ s, w k * r k = 0 := by
    simpa only [r, mul_one_div] using hshift (fun x => 1 / D x)
  apply weightedMean_error s w (stepRatio n) r alpha _ hw hm hr
  intro k hk hwk
  obtain ⟨hlo, hhi⟩ := hs k hk hwk
  have h := pointwise_estimate _ _ _ hh hh' (by positivity) he hlo hhi
  simpa only [r, mul_one_div, ← mul_div_assoc, mul_one] using h
private theorem weight_support (n k : ℕ) (hw : (weight n k : ℝ) ≠ 0) :
    0 < k ∧ Admissible n k := by
  classical
  by_contra h
  simp [weight, h] at hw

private theorem weight_mass_pos (n : ℕ) (hn : 4 ≤ n) :
    0 < ∑ k ∈ range (n + 1), (weight n k : ℝ) := by
  have h := path_card_pos n hn
  rw [Fintype.card_sigma] at h
  simp only [stepPath_card n _ hn, ← mul_sum, Fin.sum_univ_eq_sum_range] at h
  have hweight : 0 < ∑ k ∈ range (n + 1), weight n k := by omega
  exact_mod_cast hweight

private theorem weight_fraction_support (n k : ℕ) (hn : 4 ≤ n) (hw : (weight n k : ℝ) ≠ 0) :
    1/2 ≤ stepRatio n k ∧ stepRatio n k ≤ 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨_, _, hlo, hhi⟩ := weight_support n k hw
  have hlo' : n ≤ 2*k := by omega
  have hhi' : k ≤ n := by omega
  have hloR : (n : ℝ) ≤ 2*(k : ℝ) := by exact_mod_cast hlo'
  have hhiR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhi'
  unfold stepRatio
  exact ⟨(le_div_iff₀ hn').2 (by linarith), (div_le_iff₀ hn').2 (by linarith)⟩

private theorem leading_term_estimate (n : ℕ) (hn : 4 ≤ n) :
    |stepExpectation n (fun k => (k : ℝ)) / (n : ℝ) - alpha| ≤ 1648 / (n : ℝ) := by
  have hm := weight_mass_pos n hn
  have hshift : ShiftIdentity n (range (n + 1)) (fun k => (weight n k : ℝ)) := by
    intro f
    have hf := expectation_weight_shift n hn f
    dsimp only at hf
    rw [stepExpectation_eq_weights n hn] at hf
    exact (div_eq_zero_iff.mp hf).resolve_right hm.ne'
  rw [← stepExpectation_ratio n, stepExpectation_eq_weights n hn]
  exact normalized_estimate n hn _ _ (fun _ _ => by positivity) hm
    (fun k _ => weight_fraction_support n k hn) hshift

/-- Baril et al., Conjecture 3.1, for the uniform distribution on literal paths. -/
theorem leading_term_limit :
    Tendsto (fun n : ℕ => stepExpectation n (fun k => (k : ℝ)) / (n : ℝ))
      atTop (𝓝 ((1 + Real.sqrt 5) / (2 * Real.sqrt 5))) := by
  change Tendsto _ atTop (𝓝 alpha)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (g := fun n : ℕ => (1648 : ℝ) / n)
    (Eventually.of_forall fun _ => dist_nonneg)
  · filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
    rw [Real.dist_eq]
    exact leading_term_estimate n hn
  · simpa only [mul_one_div, mul_zero] using
      (tendsto_const_nhds (x := (1648 : ℝ))).mul
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))

end D5.S3.Combinatorics.Zigzag.BarilKnightPathLeadingTerm
