/- GID: D5/S3/Geometry/ProjectionRange/SightProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/ProjectionRange/SightProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Coordinate projection weights and signed-axis visibility for a finite frame. -/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Coordinate projection weights and an exact count of visible signed axes. -/

open scoped BigOperators

public section

namespace SightProjection

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The sum of the coordinate squares. -/
@[expose] def squareSum (v : ι → K) : K := ∑ j, v j ^ 2

/-- The standard basis vector at the indicated coordinate. -/
abbrev basisAxis (i : ι) : ι → K := Pi.single i 1

/-- Subtract the component parallel to the sightline from a standard axis. -/
@[expose] def screenAxis (v : ι → K) (i : ι) : ι → K :=
  fun j => basisAxis i j - (v i / squareSum v) * v j

private theorem square_basis (i : ι) : squareSum (basisAxis i : ι → K) = 1 := by
  classical
  simp [squareSum, basisAxis, Pi.single_apply]

private theorem cross_basis (v : ι → K) (i : ι) : ∑ j, basisAxis i j * v j = v i := by
  classical
  simp [basisAxis, Pi.single_apply]

private theorem screen_weight (v : ι → K) (hv : squareSum v ≠ 0) (i : ι) :
    squareSum (screenAxis v i) = 1 - v i ^ 2 / squareSum v := by
  let c := v i / squareSum v
  have expansion : squareSum (screenAxis v i) =
      squareSum (basisAxis i : ι → K) - (2 * c) * (∑ j, basisAxis i j * v j) +
        c ^ 2 * squareSum v := by
    unfold squareSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change (basisAxis i j - c * v j) ^ 2 =
      basisAxis i j ^ 2 - (2 * c) * (basisAxis i j * v j) + c ^ 2 * v j ^ 2
    ring
  rw [expansion, square_basis, cross_basis]
  dsimp [c]
  field_simp
  ring

private theorem conservation (v : ι → K) (hv : squareSum v ≠ 0) :
    (∑ i, (v i ^ 2 / squareSum v)) = 1 ∧
    (∑ i, squareSum (screenAxis v i)) = (Fintype.card ι : K) - 1 := by
  have longitudinal : (∑ i, (v i ^ 2 / squareSum v)) = 1 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
    exact div_self hv
  refine ⟨longitudinal, ?_⟩
  simp_rw [screen_weight v hv]
  rw [Finset.sum_sub_distrib, longitudinal]
  simp

/-- A principal sightline collapses its own axis and preserves all other axes. -/
theorem principal_axis (axis i : ι) :
    screenAxis (basisAxis axis : ι → K) i = if i = axis then 0 else basisAxis i := by
  funext j
  by_cases hi : i = axis
  · subst i
    rw [show screenAxis (basisAxis axis : ι → K) axis j =
        basisAxis axis j - ((basisAxis axis : ι → K) axis / squareSum (basisAxis axis)) * basisAxis axis j from rfl]
    rw [square_basis]
    simp [basisAxis, Pi.single_apply]
  · simp [screenAxis, basisAxis, Pi.single_apply, hi]

private theorem no_full_screen (v : ι → K) (hv : squareSum v ≠ 0) :
    ¬ ∀ i, squareSum (screenAxis v i) = 1 := by
  intro all_full
  have longitudinal := (conservation v hv).1
  have zero_each (i : ι) : v i ^ 2 / squareSum v = 0 := by
    have h := screen_weight v hv i
    rw [all_full] at h
    exact (sub_eq_self.mp h.symm)
  simp [zero_each] at longitudinal

section Visibility

variable [LinearOrder K] [IsStrictOrderedRing K]

omit [DecidableEq ι] in
private theorem squareSum_ne_zero (v : ι → K) (hv : v ≠ 0) : squareSum v ≠ 0 := by
  intro h
  apply hv
  funext i
  exact (Finset.sum_sq_eq_zero_iff Finset.univ v).mp h i (Finset.mem_univ i)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem screen_orthogonal (v : ι → K) (hv : squareSum v ≠ 0) (i : ι) :
    (∑ j, screenAxis v i j * v j) = 0 := by
  simp_rw [screenAxis, sub_mul, mul_assoc, ← pow_two]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, cross_basis]
  change v i - v i / squareSum v * squareSum v = 0
  rw [div_mul_cancel₀ _ hv, sub_self]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem screen_zero_iff_parallel (v : ι → K) (i : ι) :
    screenAxis v i = 0 ↔ ∃ a : K, a ≠ 0 ∧ v = a • basisAxis i := by
  constructor
  · intro zero
    have atAxis := congrFun zero i
    change basisAxis i i - (v i / squareSum v) * v i = 0 at atAxis
    simp only [basisAxis, Pi.single_eq_same] at atAxis
    have h := sub_eq_zero.mp atAxis
    have hi : v i ≠ 0 := by
      intro hz
      simp [hz] at h
    refine ⟨v i, hi, ?_⟩
    funext j
    have atJ := congrFun zero j
    change basisAxis i j - (v i / squareSum v) * v j = 0 at atJ
    change v j = v i * basisAxis i j
    rw [sub_eq_zero.mp atJ]
    calc
      v j = 1 * v j := (one_mul _).symm
      _ = v i * ((v i / squareSum v) * v j) := by rw [← mul_assoc, mul_comm (v i), ← h]
  · rintro ⟨a, ha, rfl⟩
    have scaled : squareSum (a • (basisAxis i : ι → K)) = a ^ 2 := by
      have hb := square_basis (K := K) i
      unfold squareSum at hb ⊢
      change (∑ j, (a * basisAxis i j) ^ 2) = a ^ 2
      simp_rw [mul_pow]
      rw [← Finset.mul_sum, hb, mul_one]
    have original : screenAxis (basisAxis i : ι → K) i = 0 := by
      simpa using (principal_axis (K := K) i i)
    funext j
    have atJ := congrFun original j
    change
      basisAxis i j - (basisAxis i i / squareSum (basisAxis i : ι → K)) * basisAxis i j = 0 at atJ
    rw [square_basis, div_one] at atJ
    change basisAxis i j - (a * basisAxis i i / squareSum (a • basisAxis i)) *
      (a * basisAxis i j) = 0
    rw [scaled, show a * basisAxis i i / a ^ 2 * (a * basisAxis i j) =
      basisAxis i i * basisAxis i j by field_simp [ha]]
    exact atJ

/-- A nonzero sightline gives exact weights, orthogonality and the criterion for collapse. -/
theorem projection_laws (v : ι → K) (hv : v ≠ 0) :
    (∀ i, squareSum (screenAxis v i) = 1 - v i ^ 2 / squareSum v ∧
      (∑ j, screenAxis v i j * v j) = 0) ∧
    (∑ i, v i ^ 2 / squareSum v) = 1 ∧
    (∑ i, squareSum (screenAxis v i)) = (Fintype.card ι : K) - 1 ∧
    (¬ ∀ i, squareSum (screenAxis v i) = 1) ∧
    (∀ i, screenAxis v i = 0 ↔ ∃ a : K, a ≠ 0 ∧ v = a • basisAxis i) := by
  have h := squareSum_ne_zero v hv
  exact ⟨fun i => ⟨screen_weight v h i, screen_orthogonal v h i⟩,
    (conservation v h).1, (conservation v h).2, no_full_screen v h, screen_zero_iff_parallel v⟩

/-- The sign bit selects one orientation of a coordinate axis. -/
abbrev visible (v : ι → K) (axis : ι × Bool) : Prop :=
  0 < if axis.2 then v axis.1 else -v axis.1

private def visibleEquiv (v : ι → K) :
    {axis // visible v axis} ≃ {i // v i ≠ 0} where
  toFun a := ⟨a.val.1, fun h => by simpa [visible, h] using a.property⟩
  invFun i := ⟨(i.val, decide (0 < v i.val)), by
    rcases lt_or_gt_of_ne i.property with h | h
    · simpa [visible, not_lt.mpr h.le] using (neg_pos.mpr h)
    · simp [visible, h]⟩
  left_inv a := by
    apply Subtype.ext
    rcases a with ⟨⟨i, b⟩, hb⟩
    cases b
    · have h : v i < 0 := neg_pos.mp hb
      simp [not_lt.mpr h.le]
    · have h : 0 < v i := hb
      simp [h]
  right_inv _ := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Each nonzero coordinate has exactly one visible orientation. Both `Nat.card` values
are zero for infinite support. -/
theorem visible_count (v : ι → K) :
    Nat.card {axis // visible v axis} = Nat.card {i // v i ≠ 0} :=
  Nat.card_congr (visibleEquiv v)

end Visibility

end SightProjection
