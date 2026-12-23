/- GID: D5/S3/Analytic/CalibratedWalshTilt
   generality: G
   mirror-B: D5/B/S3/Analytic/CalibratedWalshTilt
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every symmetric detector angle has a unique stationary Walsh rotation. -/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The stationarity equation for the shared detector has a unique physical tilt. -/

public section

open Set

namespace CalibratedWalshTilt

/-- The difference-mode stationary term, at physical rotation t = 1 + x. -/
@[expose] def differenceTerm (x : ℝ) : ℝ :=
  (4 + 3 * x) * (2 + 5 * x) * (6 + 2 * x + x ^ 2) ^ 2

/-- The sum-mode stationary term, at physical rotation t = 1 + x. -/
@[expose] def sumTerm (x : ℝ) : ℝ :=
  (4 + x) * (2 - 3 * x) * (6 + 10 * x + 5 * x ^ 2) ^ 2

/-- The calibrated dot product belonging to a stationary rotation. -/
@[expose] noncomputable def detectorDot (x : ℝ) : ℝ :=
  (differenceTerm x - sumTerm x) / (differenceTerm x + sumTerm x)

private theorem difference_pos (x : ℝ) (hx : 0 ≤ x) : 0 < differenceTerm x := by
  unfold differenceTerm
  positivity

private theorem sum_nonneg (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (2 / 3)) : 0 ≤ sumTerm x := by
  have hx0 := hx.1
  have hgap : 0 ≤ 2 - 3 * x := by linarith [hx.2]
  unfold sumTerm
  positivity

private theorem denominator_pos (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (2 / 3)) :
    0 < differenceTerm x + sumTerm x :=
  add_pos_of_pos_of_nonneg (difference_pos x hx.1) (sum_nonneg x hx)

private theorem difference_derivative (x : ℝ) :
    HasDerivAt differenceTerm
      ((3 * (2 + 5 * x) + (4 + 3 * x) * 5) * (6 + 2 * x + x ^ 2) ^ 2 +
        (4 + 3 * x) * (2 + 5 * x) * (2 * (6 + 2 * x + x ^ 2) * (2 + 2 * x))) x := by
  have h1 := (hasDerivAt_id x).const_mul (3 : ℝ) |>.const_add 4
  have h2 := (hasDerivAt_id x).const_mul (5 : ℝ) |>.const_add 2
  have h3 := (((hasDerivAt_id x).const_mul (2 : ℝ)).const_add 6).add (hasDerivAt_pow 2 x)
  convert (h1.mul h2).mul (h3.pow 2) using 1 <;> first | rfl | simp [id]

private theorem sum_derivative (x : ℝ) :
    HasDerivAt sumTerm
      (((2 - 3 * x) - (4 + x) * 3) * (6 + 10 * x + 5 * x ^ 2) ^ 2 +
        (4 + x) * (2 - 3 * x) * (2 * (6 + 10 * x + 5 * x ^ 2) * (10 + 10 * x))) x := by
  have h1 := (hasDerivAt_id x).const_add (4 : ℝ)
  have h2 := ((hasDerivAt_id x).const_mul (3 : ℝ)).const_sub 2
  have h3 := (((hasDerivAt_id x).const_mul (10 : ℝ)).const_add 6).add
    ((hasDerivAt_pow 2 x).const_mul 5)
  convert (h1.mul h2).mul (h3.pow 2) using 1 <;> first | rfl | (simp [id]; ring)

private theorem derivative_positive (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (2 / 3)) :
    0 < deriv detectorDot x := by
  have hx0 := hx.1
  have htail : 0 ≤ 8 - x := by linarith [hx.2]
  have hden := denominator_pos x hx
  have hd := ((difference_derivative x).sub (sum_derivative x)).div
    ((difference_derivative x).add (sum_derivative x)) hden.ne'
  change 0 < deriv ((differenceTerm - sumTerm) / (differenceTerm + sumTerm)) x
  rw [hd.deriv]
  apply div_pos _ (pow_pos hden 2)
  have hcert :
      (deriv differenceTerm x - deriv sumTerm x) * (differenceTerm x + sumTerm x) -
        (differenceTerm x - sumTerm x) * (deriv differenceTerm x + deriv sumTerm x) =
        2 * (152064 + 760320 * x + 2507136 * x ^ 2 + 5466624 * x ^ 3 +
          7357056 * x ^ 4 + 6131328 * x ^ 5 + 3218496 * x ^ 6 +
          1075200 * x ^ 7 + 213120 * x ^ 8 + 1800 * x ^ 9 * (8 - x)) := by
    rw [(difference_derivative x).deriv, (sum_derivative x).deriv]
    unfold differenceTerm sumTerm
    ring
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [← (difference_derivative x).deriv, ← (sum_derivative x).deriv, hcert]
  positivity

/-- The calibrated angle map is strictly increasing, and every dot product
in the physical unit interval gives a unique balanced rotation. -/
theorem unique_calibrated_walsh_tilt (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    let sumWeight := 1 + c
    detectorDot 0 = 0 ∧ detectorDot (2 / 3) = 1 ∧
    (∀ x ∈ Icc (0 : ℝ) (2 / 3), 0 < deriv detectorDot x) ∧
    StrictMonoOn detectorDot (Icc (0 : ℝ) (2 / 3)) ∧
    ∃! x : ℝ, x ∈ Icc (0 : ℝ) (2 / 3) ∧
      sumWeight * sumTerm x = (1 - c) * differenceTerm x := by
  have hn : Continuous differenceTerm := by unfold differenceTerm; fun_prop
  have hd : Continuous sumTerm := by unfold sumTerm; fun_prop
  have hcont : ContinuousOn detectorDot (Icc (0 : ℝ) (2 / 3)) := by
    unfold detectorDot
    exact (hn.sub hd).continuousOn.div (hn.add hd).continuousOn
      (fun x hx => (denominator_pos x hx).ne')
  have hmono : StrictMonoOn detectorDot (Icc (0 : ℝ) (2 / 3)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
      (fun x hx => derivative_positive x (interior_subset hx))
  have hstart : detectorDot 0 = 0 := by norm_num [detectorDot, sumTerm, differenceTerm]
  have hend : detectorDot (2 / 3) = 1 := by norm_num [detectorDot, sumTerm, differenceTerm]
  have hc' : c ∈ Icc (detectorDot 0) (detectorDot (2 / 3)) := by simpa [hstart, hend] using hc
  obtain ⟨x, hx, hcx⟩ := intermediate_value_Icc (by norm_num) hcont hc'
  have heq (y : ℝ) (hy : y ∈ Icc (0 : ℝ) (2 / 3)) :
      detectorDot y = c ↔ (1 + c) * sumTerm y = (1 - c) * differenceTerm y := by
    unfold detectorDot
    rw [div_eq_iff (denominator_pos y hy).ne']
    constructor <;> intro h <;> linear_combination -h
  refine ⟨hstart, hend, derivative_positive, hmono, x, ⟨hx, (heq x hx).mp hcx⟩, ?_⟩
  intro y hy
  exact hmono.injOn hy.1 hx ((heq y hy.1).mpr hy.2 |>.trans hcx.symm)

end CalibratedWalshTilt
