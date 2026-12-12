/- GID: D5/S3/Topology/QuadraticGauss/DegenerateGaussSquare
   generality: G
   mirror-B: none(waiver:finite-quadratic-gauss-infrastructure)
   mirror-E: none(waiver:finite-quadratic-gauss-infrastructure)
   anchors: []
   utility: none
   digest: A sign-valued quadratic phase has an exact Gauss square controlled by its polar radical. -/
module

public import D5.S3.Topology.QuadraticGauss.MarkedQuadraticGauss

/-! Degenerate finite quadratic Gauss sums, including the exact vanishing
criterion. The radical is the set on which the polar character is trivial. -/

@[expose] public section

namespace D5.S3.Topology.QuadraticGauss.DegenerateGaussSquare

open MarkedQuadraticGauss
open scoped BigOperators

variable {H K : Type*} [AddCommGroup H] [Fintype H] [Field K] [CharZero K]
variable {B : H → AddChar H K}

/-- The finite radical of the polar character pairing. -/
noncomputable def radicalFinset (B : H → AddChar H K) : Finset H :=
  by classical exact Finset.univ.filter (fun a => B a = 0)

private theorem polar_zero (hs : ∀ x y, B x y = B y x) : B 0 = 0 := by
  ext x
  simpa using hs 0 x

/-- The squared Gauss sum of a sign-valued phase is the group order times
its phase sum over the radical. This formula allows arbitrary degeneracy. -/
theorem response_sq_eq_card_mul_radical_sum (q : QuadraticPhase B)
    (hs : ∀ x y, B x y = B y x) (hq : ∀ a, q a ^ 2 = 1) :
    response q 0 ^ 2 = (Fintype.card H : K) * ∑ a ∈ radicalFinset B, q a := by
  classical
  have hzero : response q 0 = ∑ a, q a := by
    simp [response, polar_zero hs]
  calc
    response q 0 ^ 2 = ∑ a, response q 0 * q a := by
      rw [← Finset.mul_sum, ← hzero, pow_two]
    _ = ∑ a, response q a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← response_mul_phase q hs a]
      calc
        (response q a * q a) * q a = response q a * q a ^ 2 := by ring
        _ = response q a := by rw [hq a, mul_one]
    _ = ∑ x, q x * (∑ a, B x a) := by
      unfold response
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [hs a x]
    _ = (Fintype.card H : K) * ∑ a ∈ radicalFinset B, q a := by
      simp_rw [AddChar.sum_eq_ite, mul_ite, mul_zero]
      rw [← Finset.sum_filter, radicalFinset, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      exact mul_comm _ _

/-- When the phase is trivial on the radical, the square is the product
of the group order and the radical order. -/
theorem response_sq_of_radical_trivial (q : QuadraticPhase B)
    (hs : ∀ x y, B x y = B y x) (hq : ∀ a, q a ^ 2 = 1)
    (htriv : ∀ a, B a = 0 → q a = 1) :
    response q 0 ^ 2 = (Fintype.card H : K) * ((radicalFinset B).card : K) := by
  classical
  rw [response_sq_eq_card_mul_radical_sum q hs hq]
  congr 1
  calc
    (∑ a ∈ radicalFinset B, q a) = ∑ _a ∈ radicalFinset B, (1 : K) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact htriv a (by simpa [radicalFinset] using ha)
    _ = ((radicalFinset B).card : K) := by simp

/-- The Gauss sum vanishes exactly when the phase is nontrivial on the
polar radical. In the other case its square is an explicit positive integer. -/
theorem response_zero_iff_exists_radical_phase (q : QuadraticPhase B)
    (hs : ∀ x y, B x y = B y x) (hq : ∀ a, q a ^ 2 = 1) :
    response q 0 = 0 ↔ ∃ a, B a = 0 ∧ q a ≠ 1 := by
  classical
  constructor
  · intro hz
    by_contra! htriv
    have hrad : 0 ∈ radicalFinset B := by simp [radicalFinset, polar_zero hs]
    have hcard : ((radicalFinset B).card : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨0, hrad⟩)
    have h := response_sq_of_radical_trivial q hs hq htriv
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hcard) h.symm
  · rintro ⟨a, ha, hqa⟩
    have hresp : response q a = response q 0 := by
      simp [response, ha, polar_zero hs]
    have h := response_mul_phase q hs a
    rw [hresp] at h
    by_contra hz
    apply hqa
    exact mul_left_cancel₀ hz (by simpa using h)

end D5.S3.Topology.QuadraticGauss.DegenerateGaussSquare
