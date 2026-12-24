/- GID: D5/S3/Analysis/IntervalStreams/Arithmetic
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalStreams/Arithmetic
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Interval streams compute: exact products, ring laws up to overlap, explicit moduli. -/

module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import OmegaBuild.Commands
public import D5.S3.Analysis.IntervalStreams.LevelwiseOverlap

/-! Sums, products and inverses of interval streams, compared by levelwise overlap. -/

compile_only_with_mathlib

@[expose] public section

namespace D5.S3.Analysis.IntervalStreams.Arithmetic

open Set
open scoped Pointwise Interval
open D5.S3.Analysis.IntervalStreams.LevelwiseOverlap

universe u

variable {α : Type u}

/-- The stream all of whose intervals are `[c, c]`. -/
def const (c : α) : Stream α := ⟨fun _ => c, fun _ => c⟩

/-- Sums of intervals, endpoint by endpoint. -/
instance instAdd [Add α] : Add (Stream α) :=
  ⟨fun I J => ⟨fun k => I.lower k + J.lower k, fun k => I.upper k + J.upper k⟩⟩

/-- Reflected intervals. -/
instance instNeg [Neg α] : Neg (Stream α) :=
  ⟨fun I => ⟨fun k => -I.upper k, fun k => -I.lower k⟩⟩

/-- Products of intervals: from the least to the greatest of the four endpoint products. -/
instance instMul [Mul α] [LinearOrder α] : Mul (Stream α) :=
  ⟨fun I J =>
    ⟨fun k => min (min (I.lower k * J.lower k) (I.lower k * J.upper k))
        (min (I.upper k * J.lower k) (I.upper k * J.upper k)),
      fun k => max (max (I.lower k * J.lower k) (I.lower k * J.upper k))
        (max (I.upper k * J.lower k) (I.upper k * J.upper k))⟩⟩

/-- Inverted intervals: the reciprocal of the upper endpoint, then of the lower endpoint. -/
instance instInv [Inv α] : Inv (Stream α) :=
  ⟨fun I => ⟨fun k => (I.upper k)⁻¹, fun k => (I.lower k)⁻¹⟩⟩

/-- The upper endpoint minus the lower endpoint. -/
def width [Sub α] (I : Stream α) (k : ℕ) : α := I.upper k - I.lower k

/-- The larger absolute value of the two endpoints. -/
def magnitude [Lattice α] [AddGroup α] (I : Stream α) (k : ℕ) : α := max |I.lower k| |I.upper k|

/-- At every level both endpoints of an ordered interval lie on the same side of zero. -/
def AvoidsZero [Zero α] [LT α] (I : Stream α) : Prop := ∀ k, 0 < I.lower k ∨ I.upper k < 0

/-- From level `μ ε` on, the width is at most `ε` in absolute value. -/
def Modulus [Lattice α] [AddGroup α] (μ : α → ℕ) (I : Stream α) : Prop :=
  ∀ ε, 0 < ε → ∀ k, μ ε ≤ k → |width I k| ≤ ε

private theorem stream_ext {I J : Stream α} (h : ∀ k, I.lower k = J.lower k)
    (h' : ∀ k, I.upper k = J.upper k) : I = J := by
  cases I; cases J
  congr
  exacts [funext h, funext h']

/-- Intervals that overlap have a common point, even if one of them has its endpoints in the
wrong order. -/
private theorem common_point [LinearOrder α] {I J : Stream α} (h : Overlap (· ≤ ·) I J) (k : ℕ) :
    ∃ x, x ∈ [[I.lower k, I.upper k]] ∧ x ∈ [[J.lower k, J.upper k]] := by
  obtain ⟨h₁, h₂⟩ := h k
  simp only [mem_uIcc]
  rcases le_total (I.lower k) (I.upper k) with hI | hI
  · rcases le_total (J.lower k) (J.upper k) with hJ | hJ
    · exact ⟨max (I.lower k) (J.lower k), .inl ⟨le_max_left _ _, max_le hI h₂⟩,
        .inl ⟨le_max_right _ _, max_le h₁ hJ⟩⟩
    · exact ⟨J.lower k, .inl ⟨h₁.trans hJ, h₂⟩, .inr ⟨hJ, le_rfl⟩⟩
  · exact ⟨I.lower k, .inr ⟨hI, le_rfl⟩, .inl ⟨h₂.trans hI, h₁⟩⟩

private theorem lower_corner [Mul α] [LinearOrder α] (I J : Stream α) (k : ℕ) :
    ((I * J).lower k = I.lower k * J.lower k ∨ (I * J).lower k = I.lower k * J.upper k) ∨
      ((I * J).lower k = I.upper k * J.lower k ∨ (I * J).lower k = I.upper k * J.upper k) := by
  change (min (min _ _) (min _ _) = _ ∨ min (min _ _) (min _ _) = _) ∨
    (min (min _ _) (min _ _) = _ ∨ min (min _ _) (min _ _) = _)
  rcases min_choice (min (I.lower k * J.lower k) (I.lower k * J.upper k))
    (min (I.upper k * J.lower k) (I.upper k * J.upper k)) with h | h <;> rw [h]
  · exact .inl (min_choice _ _)
  · exact .inr (min_choice _ _)

private theorem upper_corner [Mul α] [LinearOrder α] (I J : Stream α) (k : ℕ) :
    ((I * J).upper k = I.lower k * J.lower k ∨ (I * J).upper k = I.lower k * J.upper k) ∨
      ((I * J).upper k = I.upper k * J.lower k ∨ (I * J).upper k = I.upper k * J.upper k) := by
  change (max (max _ _) (max _ _) = _ ∨ max (max _ _) (max _ _) = _) ∨
    (max (max _ _) (max _ _) = _ ∨ max (max _ _) (max _ _) = _)
  rcases max_choice (max (I.lower k * J.lower k) (I.lower k * J.upper k))
    (max (I.upper k * J.lower k) (I.upper k * J.upper k)) with h | h <;> rw [h]
  · exact .inl (max_choice _ _)
  · exact .inr (max_choice _ _)

section Ring

variable [CommRing α] [LinearOrder α] [IsOrderedRing α]

private theorem mul_mem_edge {x y c d : α} (hy : y ∈ [[c, d]]) : x * y ∈ [[x * c, x * d]] := by
  rw [mem_uIcc] at hy ⊢
  rcases le_total 0 x with h | h <;> rcases hy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact .inl ⟨mul_le_mul_of_nonneg_left h₁ h, mul_le_mul_of_nonneg_left h₂ h⟩
  · exact .inr ⟨mul_le_mul_of_nonneg_left h₁ h, mul_le_mul_of_nonneg_left h₂ h⟩
  · exact .inr ⟨mul_le_mul_of_nonpos_left h₂ h, mul_le_mul_of_nonpos_left h₁ h⟩
  · exact .inl ⟨mul_le_mul_of_nonpos_left h₂ h, mul_le_mul_of_nonpos_left h₁ h⟩

/-- A product of points of the two intervals lies in the product interval. -/
private theorem mul_mem {I J : Stream α} {k : ℕ} {x y : α}
    (hx : x ∈ [[I.lower k, I.upper k]]) (hy : y ∈ [[J.lower k, J.upper k]]) :
    x * y ∈ Icc ((I * J).lower k) ((I * J).upper k) := by
  have edge : ∀ c, c = J.lower k ∨ c = J.upper k →
      x * c ∈ Icc ((I * J).lower k) ((I * J).upper k) := by
    intro c hc
    have h := mul_mem_edge (x := c) hx
    rw [mul_comm c x, mul_comm c, mul_comm c] at h
    refine uIcc_subset_Icc ?_ ?_ h <;> rcases hc with rfl | rfl <;> constructor
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  exact uIcc_subset_Icc (edge _ (.inl rfl)) (edge _ (.inr rfl)) (mul_mem_edge hy)

omit [IsOrderedRing α] in
/-- A lower bound for the products of the endpoints is a lower bound for the product. -/
private theorem le_lower {I J : Stream α} {k : ℕ} {t : α}
    (h : ∀ x ∈ [[I.lower k, I.upper k]], ∀ y ∈ [[J.lower k, J.upper k]], t ≤ x * y) :
    t ≤ (I * J).lower k := by
  rcases lower_corner I J k with (e | e) | (e | e) <;> rw [e] <;> apply h <;> simp

omit [IsOrderedRing α] in
private theorem upper_le {I J : Stream α} {k : ℕ} {t : α}
    (h : ∀ x ∈ [[I.lower k, I.upper k]], ∀ y ∈ [[J.lower k, J.upper k]], x * y ≤ t) :
    (I * J).upper k ≤ t := by
  rcases upper_corner I J k with (e | e) | (e | e) <;> rw [e] <;> apply h <;> simp

private theorem ordered_mul (I J : Stream α) : Ordered (· ≤ ·) (I * J) := fun _ =>
  have h := mul_mem (I := I) (J := J) left_mem_uIcc left_mem_uIcc
  h.1.trans h.2

private theorem mul_mem_ordered {I J : Stream α} {k : ℕ} {x y : α}
    (hx : x ∈ [[I.lower k, I.upper k]]) (hy : y ∈ [[J.lower k, J.upper k]]) :
    x * y ∈ [[(I * J).lower k, (I * J).upper k]] :=
  Icc_subset_uIcc (mul_mem hx hy)

/-- Overlap is a congruence for sums, negatives and products of streams. The endpoints need not
be in order. -/
theorem overlap_congruence {I I' J J' : Stream α} (hI : Overlap (· ≤ ·) I I')
    (hJ : Overlap (· ≤ ·) J J') :
    Overlap (· ≤ ·) (I + J) (I' + J') ∧ Overlap (· ≤ ·) (-I) (-I') ∧
      Overlap (· ≤ ·) (I * J) (I' * J') := by
  refine ⟨fun k => ⟨add_le_add (hI k).1 (hJ k).1, add_le_add (hI k).2 (hJ k).2⟩,
    fun k => ⟨neg_le_neg (hI k).2, neg_le_neg (hI k).1⟩, fun k => ?_⟩
  obtain ⟨x, hx, hx'⟩ := common_point hI k
  obtain ⟨y, hy, hy'⟩ := common_point hJ k
  have h := mul_mem hx hy
  have h' := mul_mem hx' hy'
  exact ⟨h.1.trans h'.2, h'.1.trans h.2⟩

private theorem mul_comm' (I J : Stream α) : I * J = J * I :=
  stream_ext
    (fun _ => le_antisymm
      (le_lower fun x hx y hy => mul_comm x y ▸ (mul_mem hy hx).1)
      (le_lower fun x hx y hy => mul_comm x y ▸ (mul_mem hy hx).1))
    (fun _ => le_antisymm
      (upper_le fun x hx y hy => mul_comm x y ▸ (mul_mem hy hx).2)
      (upper_le fun x hx y hy => mul_comm x y ▸ (mul_mem hy hx).2))

/-- The endpoints of a product, times a third number, are triple products. -/
private theorem mul_sub_assoc (I J K : Stream α) (k : ℕ) :
    ((I * (J * K)).lower k ≤ ((I * J) * K).lower k) ∧
      (((I * J) * K).upper k ≤ (I * (J * K)).upper k) := by
  have corner : ∀ {p r}, (p = (I * J).lower k ∨ p = (I * J).upper k) →
      (r = K.lower k ∨ r = K.upper k) →
      p * r ∈ Icc ((I * (J * K)).lower k) ((I * (J * K)).upper k) := by
    intro p r hp hr
    have hr : r ∈ [[K.lower k, K.upper k]] := by rcases hr with rfl | rfl <;> simp
    have : ∃ x ∈ [[I.lower k, I.upper k]], ∃ y ∈ [[J.lower k, J.upper k]], p = x * y := by
      rcases hp with rfl | rfl
      · rcases lower_corner I J k with (e | e) | (e | e) <;> rw [e] <;>
          exact ⟨_, by simp, _, by simp, rfl⟩
      · rcases upper_corner I J k with (e | e) | (e | e) <;> rw [e] <;>
          exact ⟨_, by simp, _, by simp, rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := this
    rw [mul_assoc]
    exact mul_mem hx (mul_mem_ordered hy hr)
  constructor
  · rcases lower_corner (I * J) K k with (e | e) | (e | e) <;> rw [e] <;>
      exact (corner (by simp) (by simp)).1
  · rcases upper_corner (I * J) K k with (e | e) | (e | e) <;> rw [e] <;>
      exact (corner (by simp) (by simp)).2

private theorem mul_assoc' (I J K : Stream α) : (I * J) * K = I * (J * K) := by
  have h := mul_sub_assoc I J K
  have h' := mul_sub_assoc K J I
  simp only [mul_comm' K, mul_comm' J I, mul_comm' (J * K) I] at h'
  exact stream_ext (fun k => le_antisymm (h' k).1 (h k).1) (fun k => le_antisymm (h k).2 (h' k).2)

/-- Multiplying an ordered interval by a point keeps or exchanges its endpoints. -/
private theorem point_mul {I J : Stream α} {k : ℕ} (hI : I.lower k = I.upper k)
    (hJ : J.lower k ≤ J.upper k) :
    (0 ≤ I.lower k → (I * J).lower k = I.lower k * J.lower k ∧
        (I * J).upper k = I.lower k * J.upper k) ∧
      (I.lower k ≤ 0 → (I * J).lower k = I.lower k * J.upper k ∧
        (I * J).upper k = I.lower k * J.lower k) := by
  change (_ → min (min _ _) (min _ _) = _ ∧ max (max _ _) (max _ _) = _) ∧
    (_ → min (min _ _) (min _ _) = _ ∧ max (max _ _) (max _ _) = _)
  rw [← hI, min_self, max_self]
  exact ⟨fun h => have g := mul_le_mul_of_nonneg_left hJ h
      ⟨min_eq_left g, max_eq_right g⟩,
    fun h => have g := mul_le_mul_of_nonpos_left hJ h
      ⟨min_eq_right g, max_eq_left g⟩⟩

/-- The laws of a commutative ring for streams, without a quotient. Both operations are
commutative and associative on the nose, and `0` is neutral. The unit law and the law of the
negative, the latter up to overlap, hold exactly for ordered streams. Distributivity is an
inclusion of intervals for all streams, so both sides overlap; it is an equality for all ordered
`J` and `K` exactly when every interval of `I` is a point. -/
theorem ring_laws :
    (∀ I J : Stream α, I + J = J + I ∧ I * J = J * I) ∧
      (∀ I J K : Stream α, (I + J) + K = I + (J + K) ∧ (I * J) * K = I * (J * K)) ∧
      (∀ I : Stream α, const 0 + I = I ∧ (const 1 * I = I ↔ Ordered (· ≤ ·) I) ∧
        (Overlap (· ≤ ·) (I + -I) (const 0) ↔ Ordered (· ≤ ·) I)) ∧
      (∀ I J K : Stream α,
        (∀ k, (I * J + I * K).lower k ≤ (I * (J + K)).lower k ∧
          (I * (J + K)).upper k ≤ (I * J + I * K).upper k) ∧
        Overlap (· ≤ ·) (I * (J + K)) (I * J + I * K)) ∧
      ∀ I : Stream α, (∀ J K : Stream α, Ordered (· ≤ ·) J → Ordered (· ≤ ·) K →
        I * (J + K) = I * J + I * K) ↔ ∀ k, I.lower k = I.upper k := by
  have distrib : ∀ (I J K : Stream α) (k : ℕ),
      (I * J + I * K).lower k ≤ (I * (J + K)).lower k ∧
        (I * (J + K)).upper k ≤ (I * J + I * K).upper k := by
    intro I J K k
    have corner : ∀ {x y z}, x ∈ [[I.lower k, I.upper k]] → y ∈ [[J.lower k, J.upper k]] →
        z ∈ [[K.lower k, K.upper k]] →
        x * (y + z) ∈ Icc ((I * J + I * K).lower k) ((I * J + I * K).upper k) :=
      fun hx hy hz => by
        rw [mul_add]
        exact ⟨add_le_add (mul_mem hx hy).1 (mul_mem hx hz).1,
          add_le_add (mul_mem hx hy).2 (mul_mem hx hz).2⟩
    constructor
    · rcases lower_corner I (J + K) k with (e | e) | (e | e) <;> rw [e] <;>
        exact (corner (by simp) (by simp) (by simp)).1
    · rcases upper_corner I (J + K) k with (e | e) | (e | e) <;> rw [e] <;>
        exact (corner (by simp) (by simp) (by simp)).2
  refine ⟨fun I J => ⟨stream_ext (fun _ => add_comm _ _) (fun _ => add_comm _ _), mul_comm' I J⟩,
    fun I J K => ⟨stream_ext (fun _ => add_assoc _ _ _) (fun _ => add_assoc _ _ _),
      mul_assoc' I J K⟩,
    fun I => ⟨stream_ext (fun _ => zero_add _) (fun _ => zero_add _), ⟨fun h => ?_, fun h => ?_⟩,
      ⟨fun h k => ?_, fun h k => ?_⟩⟩,
    fun I J K => ⟨distrib I J K, fun k => ?_⟩, fun I => ⟨fun h k => ?_, fun h J K hJ hK => ?_⟩⟩
  · exact h ▸ ordered_mul (const 1) I
  · have := fun k => (point_mul (I := const (1 : α)) rfl (h k)).1 zero_le_one
    exact stream_ext (fun k => (this k).1.trans (one_mul _))
      (fun k => (this k).2.trans (one_mul _))
  · have : I.lower k + -I.upper k ≤ 0 := (h k).1
    simpa [← sub_eq_add_neg] using this
  · have : I.lower k + -I.upper k ≤ 0 := by simpa [← sub_eq_add_neg] using h k
    have h' : (0 : α) ≤ I.upper k + -I.lower k := by simpa [← sub_eq_add_neg] using h k
    exact ⟨this, h'⟩
  · have h := distrib I J K k
    have o := ordered_mul I (J + K) k
    exact ⟨o.trans h.2, h.1.trans o⟩
  · have e := congrArg (Stream.lower · k)
      (h (const 1) (const (-1)) (fun _ => le_rfl) (fun _ => le_rfl))
    change min (min (I.lower k * (1 + -1)) (I.lower k * (1 + -1)))
        (min (I.upper k * (1 + -1)) (I.upper k * (1 + -1))) =
      min (min (I.lower k * 1) (I.lower k * 1)) (min (I.upper k * 1) (I.upper k * 1)) +
        min (min (I.lower k * -1) (I.lower k * -1)) (min (I.upper k * -1) (I.upper k * -1)) at e
    simp only [add_neg_cancel, mul_zero, min_self, mul_one, mul_neg] at e
    have e := eq_neg_of_add_eq_zero_left e.symm
    exact le_antisymm ((le_neg.mpr (min_le_left _ _)).trans (e.ge.trans (min_le_right _ _)))
      ((le_neg.mpr (min_le_right _ _)).trans (e.ge.trans (min_le_left _ _)))
  · have both : ∀ k, (I * (J + K)).lower k = (I * J + I * K).lower k ∧
        (I * (J + K)).upper k = (I * J + I * K).upper k := by
      intro k
      have p := point_mul (I := I) (J := J + K) (h k) (add_le_add (hJ k) (hK k))
      have q := point_mul (h k) (hJ k)
      have r := point_mul (h k) (hK k)
      rcases le_total 0 (I.lower k) with g | g
      · exact ⟨(p.1 g).1.trans ((mul_add _ _ _).trans
            (congrArg₂ (· + ·) (q.1 g).1.symm (r.1 g).1.symm)),
          (p.1 g).2.trans ((mul_add _ _ _).trans
            (congrArg₂ (· + ·) (q.1 g).2.symm (r.1 g).2.symm))⟩
      · exact ⟨(p.2 g).1.trans ((mul_add _ _ _).trans
            (congrArg₂ (· + ·) (q.2 g).1.symm (r.2 g).1.symm)),
          (p.2 g).2.trans ((mul_add _ _ _).trans
            (congrArg₂ (· + ·) (q.2 g).2.symm (r.2 g).2.symm))⟩
    exact stream_ext (fun k => (both k).1) (fun k => (both k).2)

/-- Order and nesting under the operations. A product is ordered whatever its factors are. Being
nested passes to sums and negatives of all streams and to products of ordered streams, and the
magnitudes of a nested ordered stream decrease. -/
theorem nesting_preserved :
    (∀ I J : Stream α, Ordered (· ≤ ·) (I * J) ∧
      (Ordered (· ≤ ·) I → Ordered (· ≤ ·) J → Ordered (· ≤ ·) (I + J))) ∧
    (∀ I : Stream α, (Ordered (· ≤ ·) I → Ordered (· ≤ ·) (-I)) ∧
      (Nested (· ≤ ·) I → Nested (· ≤ ·) (-I) ∧
        (Ordered (· ≤ ·) I → Antitone (magnitude I)))) ∧
    ∀ I J : Stream α, Nested (· ≤ ·) I → Nested (· ≤ ·) J → Nested (· ≤ ·) (I + J) ∧
      (Ordered (· ≤ ·) I → Ordered (· ≤ ·) J → Nested (· ≤ ·) (I * J)) := by
  refine ⟨fun I J => ⟨ordered_mul I J, fun h h' k => add_le_add (h k) (h' k)⟩,
    fun I => ⟨fun h k => neg_le_neg (h k),
      fun h => ⟨fun k m hm => ⟨neg_le_neg (h k m hm).2, neg_le_neg (h k m hm).1⟩,
        fun o k m hm => ?_⟩⟩,
    fun I J hI hJ => ⟨fun k m hm => ⟨add_le_add (hI k m hm).1 (hJ k m hm).1,
      add_le_add (hI k m hm).2 (hJ k m hm).2⟩, fun oI oJ k m hm => ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := h k m hm
    exact max_le (abs_le_max_abs_abs h₁ ((o m).trans h₂)) (abs_le_max_abs_abs (h₁.trans (o m)) h₂)
  · have inside : ∀ {I : Stream α}, Nested (· ≤ ·) I → Ordered (· ≤ ·) I →
        [[I.lower m, I.upper m]] ⊆ [[I.lower k, I.upper k]] := fun {I} h o => by
      rw [uIcc_of_le (o m), uIcc_of_le (o k)]
      exact Icc_subset_Icc (h k m hm).1 (h k m hm).2
    exact ⟨le_lower fun x hx y hy => (mul_mem (inside hI oI hx) (inside hJ oJ hy)).1,
      upper_le fun x hx y hy => (mul_mem (inside hI oI hx) (inside hJ oJ hy)).2⟩

end Ring

section StrictRing

variable [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]

private theorem two_mul_max_abs (a b : α) : 2 * max |a| |b| = |a + b| + |b - a| := by
  rcases abs_cases a with ha | ha <;> rcases abs_cases b with hb | hb <;>
    rcases abs_cases (a + b) with hs | hs <;> rcases abs_cases (b - a) with hd | hd <;>
    rcases max_cases |a| |b| with hm | hm <;> linarith

/-- The exact width of a product, for all streams: with `m = magnitude` and `w = |width|`, it is
the largest of `m I * w J`, `m J * w I` and `m I * w J + m J * w I - w I * w J`. In particular it
is at most `m I * w J + m J * w I`, and at least each of these two terms. -/
theorem width_mul (I J : Stream α) (k : ℕ) :
    width (I * J) k =
      max (max (magnitude I k * |width J k|) (magnitude J k * |width I k|))
        (magnitude I k * |width J k| + magnitude J k * |width I k| -
          |width I k| * |width J k|) := by
  have gap : ∀ {x y x' y'}, x ∈ [[I.lower k, I.upper k]] → y ∈ [[J.lower k, J.upper k]] →
      x' ∈ [[I.lower k, I.upper k]] → y' ∈ [[J.lower k, J.upper k]] →
      x * y - x' * y' ≤ width (I * J) k := fun hx hy hx' hy' =>
    sub_le_sub (mul_mem hx hy).2 (mul_mem hx' hy').1
  have hw : width (I * J) k = (I * J).upper k - (I * J).lower k := rfl
  have la : I.lower k ∈ [[I.lower k, I.upper k]] := left_mem_uIcc
  have lb : I.upper k ∈ [[I.lower k, I.upper k]] := right_mem_uIcc
  have lc : J.lower k ∈ [[J.lower k, J.upper k]] := left_mem_uIcc
  have ld : J.upper k ∈ [[J.lower k, J.upper k]] := right_mem_uIcc
  have hlow := lower_corner I J k
  have hupp := upper_corner I J k
  have mI := two_mul_max_abs (I.lower k) (I.upper k)
  have mJ := two_mul_max_abs (J.lower k) (J.upper k)
  simp only [magnitude, show width I k = I.upper k - I.lower k from rfl,
    show width J k = J.upper k - J.lower k from rfl]
  generalize width (I * J) k = W at *
  generalize (I * J).upper k = U at *
  generalize (I * J).lower k = L at *
  generalize I.lower k = a at *
  generalize I.upper k = b at *
  generalize J.lower k = c at *
  generalize J.upper k = d at *
  have cross : 2 * (max |a| |b| * |d - c| + max |c| |d| * |b - a| - |b - a| * |d - c|) =
      |(b - a) * (c + d)| + |(a + b) * (d - c)| := by
    rw [abs_mul, abs_mul]
    linear_combination |d - c| * mI + |b - a| * mJ
  apply le_antisymm
  · have t₁ := le_max_left (max (max |a| |b| * |d - c|) (max |c| |d| * |b - a|))
      (max |a| |b| * |d - c| + max |c| |d| * |b - a| - |b - a| * |d - c|)
    have t₂ := le_max_right (max (max |a| |b| * |d - c|) (max |c| |d| * |b - a|))
      (max |a| |b| * |d - c| + max |c| |d| * |b - a| - |b - a| * |d - c|)
    have s₁ := (le_max_left _ _).trans t₁
    have s₂ := (le_max_right _ _).trans t₁
    have ea := (mul_le_mul_of_nonneg_right (le_max_left |a| |b|) (abs_nonneg (d - c))).trans s₁
    have eb := (mul_le_mul_of_nonneg_right (le_max_right |a| |b|) (abs_nonneg (d - c))).trans s₁
    have ec := (mul_le_mul_of_nonneg_right (le_max_left |c| |d|) (abs_nonneg (b - a))).trans s₂
    have ed := (mul_le_mul_of_nonneg_right (le_max_right |c| |d|) (abs_nonneg (b - a))).trans s₂
    rw [← abs_mul] at ea eb ec ed
    have ea := abs_le.mp ea
    have eb := abs_le.mp eb
    have ec := abs_le.mp ec
    have ed := abs_le.mp ed
    have x₁ := le_abs_self ((b - a) * (c + d))
    have x₂ := neg_abs_le ((b - a) * (c + d))
    have y₁ := le_abs_self ((a + b) * (d - c))
    have y₂ := neg_abs_le ((a + b) * (d - c))
    generalize max (max (max |a| |b| * |d - c|) (max |c| |d| * |b - a|)) _ = T at *
    rw [hw]
    rcases hlow with (h | h) | (h | h) <;> rcases hupp with (g | g) | (g | g) <;> rw [h, g] <;>
      linarith
  · have edge : ∀ {x y z : α}, x * y - x * z ≤ W → x * z - x * y ≤ W → |x| * |y - z| ≤ W := by
      intro x y z h h'
      rw [← abs_mul, abs_le]
      constructor <;> linarith
    refine max_le (max_le ?_ ?_) ?_
    · rcases max_choice |a| |b| with h | h <;> rw [h]
      · exact edge (gap la ld la lc) (gap la lc la ld)
      · exact edge (gap lb ld lb lc) (gap lb lc lb ld)
    · rcases max_choice |c| |d| with h | h <;> rw [h]
      · refine edge ?_ ?_ <;> rw [mul_comm c, mul_comm c]
        exacts [gap lb lc la lc, gap la lc lb lc]
      · refine edge ?_ ?_ <;> rw [mul_comm d, mul_comm d]
        exacts [gap lb ld la ld, gap la ld lb ld]
    · have p₁ := gap lb ld la lc
      have p₂ := gap la lc lb ld
      have p₃ := gap lb lc la ld
      have p₄ := gap la ld lb lc
      rcases abs_cases ((b - a) * (c + d)) with hx | hx <;>
        rcases abs_cases ((a + b) * (d - c)) with hy | hy <;> linarith

end StrictRing

section Field

variable [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- The product interval consists exactly of the products of points of the two intervals. No
completeness is used, and the endpoints need not be in order. -/
theorem product_range (I J : Stream α) (k : ℕ) :
    Icc ((I * J).lower k) ((I * J).upper k) =
      [[I.lower k, I.upper k]] * [[J.lower k, J.upper k]] := by
  apply Subset.antisymm
  · intro z hz
    have fixl : ∀ x ∈ [[I.lower k, I.upper k]], [[x * J.lower k, x * J.upper k]] ⊆
        [[I.lower k, I.upper k]] * [[J.lower k, J.upper k]] := fun x hx => by
      rw [← image_const_mul_uIcc]
      rintro _ ⟨y, hy, rfl⟩
      exact mul_mem_mul hx hy
    have fixr : ∀ y ∈ [[J.lower k, J.upper k]], [[I.lower k * y, I.upper k * y]] ⊆
        [[I.lower k, I.upper k]] * [[J.lower k, J.upper k]] := fun y hy => by
      rw [← image_mul_const_uIcc]
      rintro _ ⟨x, hx, rfl⟩
      exact mul_mem_mul hx hy
    have side : ∀ {p q : α}, [[p, q]] ⊆ [[I.lower k, I.upper k]] * [[J.lower k, J.upper k]] →
        z ∉ [[I.lower k, I.upper k]] * [[J.lower k, J.upper k]] →
        (z < p ∧ z < q) ∨ (p < z ∧ q < z) := by
      intro p q hs hz
      have := fun g => hz (hs g)
      simp only [mem_uIcc, imp_false, not_or, not_and_or, not_le] at this
      rcases this with ⟨a | a, b | b⟩
      exacts [.inl ⟨a, b⟩, absurd a b.not_gt, absurd a b.not_gt, .inr ⟨b, a⟩]
    by_contra out
    have e₁ := side (fixl _ left_mem_uIcc) out
    have e₂ := side (fixr _ left_mem_uIcc) out
    have e₃ := side (fixr _ right_mem_uIcc) out
    rcases e₁ with ⟨p, q⟩ | ⟨p, q⟩
    · have r := (e₂.resolve_right fun g => lt_asymm p g.1).2
      have s := (e₃.resolve_right fun g => lt_asymm q g.1).2
      exact hz.1.not_gt (lt_min (lt_min p q) (lt_min r s))
    · have r := (e₂.resolve_left fun g => lt_asymm p g.1).2
      have s := (e₃.resolve_left fun g => lt_asymm q g.1).2
      exact hz.2.not_gt (max_lt (max_lt p q) (max_lt r s))
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact mul_mem hx hy

private theorem neg_mul' (I J : Stream α) : -I * J = -(I * J) := by
  refine stream_ext (fun k => ?_) (fun k => ?_)
  · change min (min (-I.upper k * _) (-I.upper k * _)) (min (-I.lower k * _) (-I.lower k * _)) =
      -max (max _ _) (max _ _)
    simp only [neg_mul, min_neg_neg, max_comm]
  · change max (max (-I.upper k * _) (-I.upper k * _)) (max (-I.lower k * _) (-I.lower k * _)) =
      -min (min _ _) (min _ _)
    simp only [neg_mul, max_neg_neg, min_comm]

/-- Moduli of the operations. For a product, `A` and `B` bound the magnitudes; for nested
ordered streams the magnitudes at level `0` do so. For an inverse, both endpoints have absolute
value at least `δ` from level `N` on. -/
theorem explicit_moduli {I J : Stream α} {μ ν : α → ℕ} (hI : Modulus μ I) (hJ : Modulus ν J) :
    Modulus (fun ε => max (μ (ε / 2)) (ν (ε / 2))) (I + J) ∧
      (∀ A B, (∀ k, magnitude I k ≤ A) → (∀ k, magnitude J k ≤ B) →
        Modulus (fun ε => max (μ (ε / (2 * B))) (ν (ε / (2 * A)))) (I * J)) ∧
      ∀ δ N, 0 < δ → (∀ k, N ≤ k → δ ≤ |I.lower k| ∧ δ ≤ |I.upper k|) →
        Modulus (fun ε => max N (μ (δ ^ 2 * ε))) I⁻¹ := by
  refine ⟨fun ε hε k hk => ?_, fun A B hA hB ε hε k hk => ?_, fun δ N hδ hN ε hε k hk => ?_⟩
  · have h := hI _ (half_pos hε) k ((le_max_left _ _).trans hk)
    have h' := hJ _ (half_pos hε) k ((le_max_right _ _).trans hk)
    calc |width (I + J) k| = |width I k + width J k| :=
          congrArg _ (add_sub_add_comm _ _ _ _)
      _ ≤ |width I k| + |width J k| := abs_add_le _ _
      _ ≤ ε := by linarith
  · have part : ∀ {S : Stream α} {κ : α → ℕ} {C m : α}, Modulus κ S → 0 ≤ m → m ≤ C →
        κ (ε / (2 * C)) ≤ k → m * |width S k| ≤ ε / 2 := by
      intro S κ C m hS hm hC hκ
      rcases (hm.trans hC).eq_or_lt with h | h
      · rw [le_antisymm (hC.trans h.ge) hm, zero_mul]
        exact (half_pos hε).le
      · calc m * |width S k| ≤ C * (ε / (2 * C)) :=
              mul_le_mul hC (hS _ (by positivity) k hκ) (abs_nonneg _) h.le
          _ = ε / 2 := by field_simp
    have mI : 0 ≤ magnitude I k := (abs_nonneg _).trans (le_max_left _ _)
    have mJ : 0 ≤ magnitude J k := (abs_nonneg _).trans (le_max_left _ _)
    have h := part hJ mI (hA k) ((le_max_right _ _).trans hk)
    have h' := part hI mJ (hB k) ((le_max_left _ _).trans hk)
    have hw : 0 ≤ width (I * J) k := sub_nonneg.mpr (ordered_mul I J k)
    rw [abs_of_nonneg hw, width_mul]
    have := mul_nonneg (abs_nonneg (width I k)) (abs_nonneg (width J k))
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)
  · obtain ⟨hl, hu⟩ := hN k ((le_max_left _ _).trans hk)
    have h := hI (δ ^ 2 * ε) (by positivity) k ((le_max_right _ _).trans hk)
    have l0 : I.lower k ≠ 0 := abs_pos.mp (hδ.trans_le hl)
    have u0 : I.upper k ≠ 0 := abs_pos.mp (hδ.trans_le hu)
    have e : width I⁻¹ k = width I k / (I.lower k * I.upper k) := by
      change (I.lower k)⁻¹ - (I.upper k)⁻¹ = (I.upper k - I.lower k) / _
      field_simp
    have hp : δ ^ 2 ≤ |I.lower k| * |I.upper k| := by
      rw [sq]
      exact mul_le_mul hl hu hδ.le (abs_nonneg _)
    rw [e, abs_div, abs_mul, div_le_iff₀ (lt_of_lt_of_le (by positivity) hp)]
    calc |width I k| ≤ δ ^ 2 * ε := h
      _ ≤ |I.lower k| * |I.upper k| * ε := mul_le_mul_of_nonneg_right hp hε.le
      _ = _ := mul_comm _ _

omit [Field α] [IsStrictOrderedRing α] in
private theorem keep_lower {I : Stream α} (h : Keeps (· ≤ ·) I) {k : ℕ} {x : α}
    (hx : x < I.lower k) : ∃ N, ∀ m, N ≤ m → x < I.lower m := by
  obtain ⟨N, hN⟩ := (h k x).1 hx.not_ge
  exact ⟨N, fun m hm => lt_of_not_ge (hN m hm)⟩

omit [Field α] [IsStrictOrderedRing α] in
private theorem keep_upper {I : Stream α} (h : Keeps (· ≤ ·) I) {k : ℕ} {x : α}
    (hx : I.upper k < x) : ∃ N, ∀ m, N ≤ m → I.upper m < x := by
  obtain ⟨N, hN⟩ := (h k x).2 hx.not_ge
  exact ⟨N, fun m hm => lt_of_not_ge (hN m hm)⟩

/-- Endpoints of a stream that keeps its bounds eventually lie within `ε` of the bounds given at
level `k`. -/
private theorem near {I : Stream α} (h : Keeps (· ≤ ·) I) (k : ℕ) {ε : α} (hε : 0 < ε) :
    ∃ N, ∀ m, N ≤ m → I.lower k - ε < I.lower m ∧ I.upper m < I.upper k + ε := by
  obtain ⟨N, hN⟩ := keep_lower h (sub_lt_self (I.lower k) hε)
  obtain ⟨M, hM⟩ := keep_upper h (lt_add_of_pos_right (I.upper k) hε)
  exact ⟨max N M, fun m hm => ⟨hN m ((le_max_left _ _).trans hm),
    hM m ((le_max_right _ _).trans hm)⟩⟩

private theorem keeps_neg {I : Stream α} (h : Keeps (· ≤ ·) I) : Keeps (· ≤ ·) (-I) := by
  intro k x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨N, hN⟩ := (h k (-x)).2 fun g => hx (neg_le.mp g)
    exact ⟨N, fun m hm g => hN m hm (neg_le.mp g)⟩
  · obtain ⟨N, hN⟩ := (h k (-x)).1 fun g => hx (le_neg.mp g)
    exact ⟨N, fun m hm g => hN m hm (le_neg.mp g)⟩

/-- A strict lower bound for the products of two ordered intervals survives a small enlargement
of both intervals. -/
private theorem margin {a b c d x t : α} (hab : a ≤ b) (hcd : c ≤ d) (hxt : x < t)
    (h : ∀ p ∈ Icc a b, ∀ q ∈ Icc c d, t ≤ p * q) :
    ∃ ε > 0, ∀ p q, a - ε < p → p < b + ε → c - ε < q → q < d + ε → x < p * q := by
  have retract : ∀ {a b p ε : α}, a ≤ b → 0 < ε → a - ε < p → p < b + ε →
      ∃ p' ∈ Icc a b, |p - p'| ≤ ε := by
    intro a b p ε hab hε h₁ h₂
    refine ⟨max a (min p b), ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩, ?_⟩
    rw [abs_le]
    rcases max_cases a (min p b) with g | g <;> rcases min_cases p b with g' | g' <;>
      constructor <;> linarith
  have size : ∀ {a b p : α}, p ∈ Icc a b → |p| ≤ |a| + |b| := fun {a b p} hp => abs_le.mpr
    ⟨by linarith [neg_abs_le a, abs_nonneg b, hp.1],
      by linarith [le_abs_self b, abs_nonneg a, hp.2]⟩
  let S := |a| + |b| + (|c| + |d|) + 1
  have hS : 0 < S := by positivity
  let ε := min 1 ((t - x) / (2 * S))
  have hε : 0 < ε := lt_min one_pos (div_pos (sub_pos.mpr hxt) (by positivity))
  have hεS : ε * S < t - x := by
    have : ε * S ≤ (t - x) / (2 * S) * S := mul_le_mul_of_nonneg_right (min_le_right _ _) hS.le
    have e : (t - x) / (2 * S) * S = (t - x) / 2 := by field_simp
    linarith
  refine ⟨ε, hε, fun p q h₁ h₂ h₃ h₄ => ?_⟩
  obtain ⟨p', hp', hp⟩ := retract hab hε h₁ h₂
  obtain ⟨q', hq', hq⟩ := retract hcd hε h₃ h₄
  have b₁ : |p' * (q - q')| ≤ (|a| + |b|) * ε := by
    rw [abs_mul]
    exact mul_le_mul (size hp') hq (abs_nonneg _) (by positivity)
  have b₂ : |(p - p') * q| ≤ ε * (|c| + |d| + 1) := by
    rw [abs_mul]
    refine mul_le_mul hp ?_ (abs_nonneg _) hε.le
    have : |q| ≤ |q'| + |q - q'| := by simpa using abs_add_le q' (q - q')
    linarith [size hq', min_le_left 1 ((t - x) / (2 * S))]
  have e : p * q = p' * q' + p' * (q - q') + (p - p') * q := by ring
  have e' : ε * S = (|a| + |b|) * ε + ε * (|c| + |d| + 1) := by ring
  linarith [h p' hp' q' hq', neg_abs_le (p' * (q - q')), neg_abs_le ((p - p') * q)]

/-- The keeping of bounds passes to sums and negatives of all streams and to products of ordered
streams. -/
theorem bounds_preserved :
    (∀ I : Stream α, Keeps (· ≤ ·) I → Keeps (· ≤ ·) (-I)) ∧
    ∀ I J : Stream α, Keeps (· ≤ ·) I → Keeps (· ≤ ·) J → Keeps (· ≤ ·) (I + J) ∧
      (Ordered (· ≤ ·) I → Ordered (· ≤ ·) J → Keeps (· ≤ ·) (I * J)) := by
  refine ⟨fun _ => keeps_neg,
    fun I J hI hJ => ⟨fun k x => ⟨fun hx => ?_, fun hx => ?_⟩, fun oI oJ k x => ?_⟩⟩
  · have hx : x < I.lower k + J.lower k := lt_of_not_ge hx
    have hε : 0 < (I.lower k + J.lower k - x) / 2 := half_pos (sub_pos.mpr hx)
    obtain ⟨N, hN⟩ := near hI k hε
    obtain ⟨M, hM⟩ := near hJ k hε
    refine ⟨max N M, fun m hm => not_le.mpr ?_⟩
    have h₁ := (hN m ((le_max_left _ _).trans hm)).1
    have h₂ := (hM m ((le_max_right _ _).trans hm)).1
    change x < I.lower m + J.lower m
    linarith
  · have hx : I.upper k + J.upper k < x := lt_of_not_ge hx
    have hε : 0 < (x - (I.upper k + J.upper k)) / 2 := half_pos (sub_pos.mpr hx)
    obtain ⟨N, hN⟩ := near hI k hε
    obtain ⟨M, hM⟩ := near hJ k hε
    refine ⟨max N M, fun m hm => not_le.mpr ?_⟩
    have h₁ := (hN m ((le_max_left _ _).trans hm)).2
    have h₂ := (hM m ((le_max_right _ _).trans hm)).2
    change I.upper m + J.upper m < x
    linarith
  · have low : ∀ {I : Stream α}, Keeps (· ≤ ·) I → Ordered (· ≤ ·) I → ∀ x,
        ¬ (I * J).lower k ≤ x → ∃ N, ∀ m, N ≤ m → ¬ (I * J).lower m ≤ x := by
      intro I hI oI x hx
      obtain ⟨ε, hε, h⟩ := margin (oI k) (oJ k) (lt_of_not_ge hx) fun p hp q hq =>
        (mul_mem (Icc_subset_uIcc hp) (Icc_subset_uIcc hq)).1
      obtain ⟨N, hN⟩ := near hI k hε
      obtain ⟨M, hM⟩ := near hJ k hε
      refine ⟨max N M, fun m hm => not_le.mpr ?_⟩
      have h₁ := hN m ((le_max_left _ _).trans hm)
      have h₂ := hM m ((le_max_right _ _).trans hm)
      have := oI m
      have := oJ m
      rcases lower_corner I J m with (e | e) | (e | e) <;> rw [e] <;> apply h <;> linarith
    refine ⟨low hI oI x, fun hx => ?_⟩
    obtain ⟨N, hN⟩ := low (keeps_neg hI) (fun k => neg_le_neg (oI k)) (-x) (by
      rw [neg_mul']
      exact fun g => hx (neg_le_neg_iff.mp g))
    refine ⟨N, fun m hm g => hN m hm ?_⟩
    rw [neg_mul']
    exact neg_le_neg g

/-- The order of the endpoints cannot be dropped from the statements on products: every interval
with its endpoints in the wrong order begins a nested stream whose product with `1` is not nested
and does not keep its bounds. -/
theorem order_not_removable {x y : α} (hxy : x < y) :
    ∃ I : Stream α, I.lower 0 = y ∧ I.upper 0 = x ∧ Nested (· ≤ ·) I ∧ Keeps (· ≤ ·) I ∧
      ¬ Nested (· ≤ ·) (const 1 * I) ∧ ¬ Keeps (· ≤ ·) (const 1 * I) := by
  let I : Stream α := ⟨fun k => if k = 0 then y else y + 1, fun k => if k = 0 then x else x - 1⟩
  have n : Nested (· ≤ ·) I := fun k m hm => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨le_rfl, le_rfl⟩
      · simp [I, hm.ne']
    · have hm : m ≠ 0 := (hk.trans_le hm).ne'
      simp [I, hm, hk.ne']
  have first : (const 1 * I).lower 0 = x := by
    change min (min (1 * y) (1 * x)) (min (1 * y) (1 * x)) = x
    simp [hxy.le]
  have later : ∀ m, m ≠ 0 → (const 1 * I).lower m = x - 1 := fun m hm => by
    change min (min (1 * I.lower m) (1 * I.upper m)) (min (1 * I.lower m) (1 * I.upper m)) = x - 1
    simp only [I, hm, if_false, one_mul, min_self]
    exact min_eq_right (by linarith)
  refine ⟨I, rfl, rfl, n, fun k t => ⟨fun h => ⟨k, fun m hm g => h ((n k m hm).1.trans g)⟩,
    fun h => ⟨k, fun m hm g => h (g.trans (n k m hm).2)⟩⟩, fun h => ?_, fun h => ?_⟩
  · have := (h 0 1 (Nat.zero_le 1)).1
    rw [first, later 1 one_ne_zero] at this
    exact (sub_lt_self x one_pos).not_ge this
  · obtain ⟨N, hN⟩ := (h 0 (x - 1)).1 (by rw [first]; exact (sub_lt_self x one_pos).not_ge)
    exact hN (N + 1) (Nat.le_succ N) (later _ (Nat.succ_ne_zero N)).le

private theorem inv_flip {x y : α} (h : 0 < x ∨ y < 0) (hxy : x ≤ y) : y⁻¹ ≤ x⁻¹ := by
  rcases h with h | h
  · exact inv_anti₀ h hxy
  · exact (inv_le_inv_of_neg h (hxy.trans_lt h)).mpr hxy

/-- Laws of the inverse. The inverse of an ordered stream is ordered exactly when each interval
lies on one side of zero or is `[0, 0]`. A stream times its inverse overlaps `1` exactly when no
interval is `[0, 0]`. On streams that avoid zero the inverse respects overlap, and on ordered ones
among them it also reflects overlap. The inverse of an ordered stream that avoids zero inherits
nesting and the keeping of bounds. -/
theorem inverse_laws :
    (∀ I : Stream α, (Ordered (· ≤ ·) I → (Ordered (· ≤ ·) I⁻¹ ↔
        ∀ k, (0 < I.lower k ∨ I.upper k < 0) ∨ (I.lower k = 0 ∧ I.upper k = 0))) ∧
      (Overlap (· ≤ ·) (I * I⁻¹) (const 1) ↔ ∀ k, ¬ (I.lower k = 0 ∧ I.upper k = 0))) ∧
    (∀ I J : Stream α, AvoidsZero I → AvoidsZero J →
      (Overlap (· ≤ ·) I J → Overlap (· ≤ ·) I⁻¹ J⁻¹) ∧
        (Ordered (· ≤ ·) I → Ordered (· ≤ ·) J → Overlap (· ≤ ·) I⁻¹ J⁻¹ →
          Overlap (· ≤ ·) I J)) ∧
    ∀ I : Stream α, AvoidsZero I → Ordered (· ≤ ·) I →
      (Nested (· ≤ ·) I → Nested (· ≤ ·) I⁻¹) ∧ (Keeps (· ≤ ·) I → Keeps (· ≤ ·) I⁻¹) := by
  have respects : ∀ I J : Stream α, AvoidsZero I → AvoidsZero J → Overlap (· ≤ ·) I J →
      Overlap (· ≤ ·) I⁻¹ J⁻¹ := by
    intro I J hI hJ h k
    obtain ⟨h₁, h₂⟩ := h k
    refine ⟨inv_flip ?_ h₂, inv_flip ?_ h₁⟩
    · exact (hJ k).elim .inl fun g => (hI k).elim (fun g' => absurd (g'.trans_le h₁) g.not_gt) .inr
    · exact (hI k).elim .inl fun g => (hJ k).elim (fun g' => absurd (g'.trans_le h₂) g.not_gt) .inr
  have avoids : ∀ {I : Stream α}, AvoidsZero I → Ordered (· ≤ ·) I → AvoidsZero I⁻¹ :=
    fun {I} h o k => (h k).imp (fun g => inv_pos.mpr (g.trans_le (o k)))
      fun g => inv_neg''.mpr ((o k).trans_lt g)
  have twice : ∀ I : Stream α, I⁻¹⁻¹ = I := fun I =>
    stream_ext (fun _ => inv_inv _) (fun _ => inv_inv _)
  refine ⟨fun I => ⟨fun o => ⟨fun h k => ?_, fun h k => ?_⟩, fun h k => ?_, fun h k => ?_⟩,
    fun I J hI hJ => ⟨respects I J hI hJ, fun oI oJ h => ?_⟩,
    fun I hI o => ⟨fun h k m hm => ?_, fun h k x => ?_⟩⟩
  · have h : (I.upper k)⁻¹ ≤ (I.lower k)⁻¹ := h k
    have o := o k
    rcases lt_or_ge 0 (I.lower k) with a | a
    · exact .inl (.inl a)
    rcases lt_or_ge (I.upper k) 0 with b | b
    · exact .inl (.inr b)
    have l := h.trans (inv_nonpos.mpr a)
    have u := (inv_nonneg.mpr b).trans h
    exact .inr ⟨le_antisymm a (inv_nonneg.mp u), le_antisymm (inv_nonpos.mp l) b⟩
  · change (I.upper k)⁻¹ ≤ (I.lower k)⁻¹
    rcases h k with a | ⟨a, b⟩
    · exact inv_flip a (o k)
    · rw [a, b]
  · rintro ⟨a, b⟩
    have : (1 : α) ≤ (I * I⁻¹).upper k := (h k).2
    have e : (I * I⁻¹).upper k = 0 := by
      rcases upper_corner I I⁻¹ k with (e | e) | (e | e) <;> rw [e] <;> simp [a, b]
    exact (zero_lt_one (α := α)).not_ge (e ▸ this)
  · have : (1 : α) ∈ Icc ((I * I⁻¹).lower k) ((I * I⁻¹).upper k) := by
      by_cases a : I.lower k = 0
      · have b : I.upper k ≠ 0 := fun b => h k ⟨a, b⟩
        rw [← mul_inv_cancel₀ b]
        exact mul_mem right_mem_uIcc left_mem_uIcc
      · rw [← mul_inv_cancel₀ a]
        exact mul_mem left_mem_uIcc right_mem_uIcc
    exact this
  · have := respects _ _ (avoids hI oI) (avoids hJ oJ) h
    rwa [twice, twice] at this
  · obtain ⟨h₁, h₂⟩ := h k m hm
    have o := o m
    exact ⟨inv_flip ((hI k).imp (fun g => g.trans_le (h₁.trans o)) id) h₂,
      inv_flip ((hI k).imp id fun g => (o.trans h₂).trans_lt g) h₁⟩
  · rcases hI k with g | g
    · obtain ⟨N, hN⟩ := keep_lower h g
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · have hx : x < (I.upper k)⁻¹ := lt_of_not_ge hx
        rcases le_or_gt x 0 with x0 | x0
        · exact ⟨N, fun m hm => not_le.mpr
            (x0.trans_lt (inv_pos.mpr ((hN m hm).trans_le (o m))))⟩
        obtain ⟨M, hM⟩ := keep_upper h ((lt_inv_comm₀ x0 (g.trans_le (o k))).mp hx)
        exact ⟨max N M, fun m hm => not_le.mpr ((lt_inv_comm₀ x0
          ((hN m ((le_max_left _ _).trans hm)).trans_le (o m))).mpr
            (hM m ((le_max_right _ _).trans hm)))⟩
      · have hx : (I.lower k)⁻¹ < x := lt_of_not_ge hx
        have x0 := (inv_pos.mpr g).trans hx
        obtain ⟨M, hM⟩ := keep_lower h ((inv_lt_comm₀ g x0).mp hx)
        exact ⟨max N M, fun m hm => not_le.mpr ((inv_lt_comm₀
          (hN m ((le_max_left _ _).trans hm)) x0).mpr
            (hM m ((le_max_right _ _).trans hm)))⟩
    · obtain ⟨N, hN⟩ := keep_upper h g
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · have hx : x < (I.upper k)⁻¹ := lt_of_not_ge hx
        have x0 := hx.trans (inv_neg''.mpr g)
        obtain ⟨M, hM⟩ := keep_upper h ((lt_inv_of_neg x0 g).mp hx)
        exact ⟨max N M, fun m hm => not_le.mpr ((lt_inv_of_neg x0
          (hN m ((le_max_left _ _).trans hm))).mpr
            (hM m ((le_max_right _ _).trans hm)))⟩
      · have hx : (I.lower k)⁻¹ < x := lt_of_not_ge hx
        rcases le_or_gt 0 x with x0 | x0
        · exact ⟨N, fun m hm => not_le.mpr
            ((inv_neg''.mpr ((o m).trans_lt (hN m hm))).trans_le x0)⟩
        obtain ⟨M, hM⟩ := keep_lower h ((inv_lt_of_neg ((o k).trans_lt g) x0).mp hx)
        exact ⟨max N M, fun m hm => not_le.mpr ((inv_lt_of_neg
          ((o m).trans_lt (hN m ((le_max_left _ _).trans hm))) x0).mpr
            (hM m ((le_max_right _ _).trans hm)))⟩

end Field

end D5.S3.Analysis.IntervalStreams.Arithmetic
