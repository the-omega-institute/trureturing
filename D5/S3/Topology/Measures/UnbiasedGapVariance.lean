/- GID: D5/S3/Topology/Measures/UnbiasedGapVariance
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/UnbiasedGapVariance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On a finite real grid the neighboring levels uniquely minimize the squared error at a fixed mean. -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Topology.Measures.UnbiasedGapVariance

open Finset

/-- The squared rounding error averaged over the finite grid. -/
def squaredError (G : Finset ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ y ∈ G, p y * (y - x)^2

/-- The shared-phase squared readout as a function of its transverse fraction. -/
noncomputable def sharedSquare (x : ℝ) : ℝ := (16*x - 8*x^2)/9

/-- Weights on the two levels bracketing the prescribed mean. -/
noncomputable def adjacent (a b x y : ℝ) : ℝ := by
  classical
  exact (if y = a then (b-x)/(b-a) else 0) + (if y = b then (x-a)/(b-a) else 0)

private theorem two_sites (G : Finset ℝ) {a b : ℝ} (ha : a ∈ G) (hb : b ∈ G)
    (A B : ℝ) (f : ℝ → ℝ) :
    (∑ y ∈ G, ((if y = a then A else 0) + (if y = b then B else 0))*f y) =
      A*f a + B*f b := by
  classical
  simp_rw [add_mul, ite_mul, zero_mul]
  simp [sum_add_distrib, ha, hb]

private theorem residual_id (G : Finset ℝ) (p : ℝ → ℝ) (a b x : ℝ)
    (hm : ∑ y ∈ G, p y = 1) (hx : ∑ y ∈ G, p y*y = x) :
    squaredError G p x = (x-a)*(b-x) + ∑ y ∈ G, p y*((y-a)*(y-b)) := by
  have point (y : ℝ) : p y*(y-x)^2 =
      p y*((y-a)*(y-b)) + (p y*y)*(a+b-2*x) + p y*(x^2-a*b) := by ring
  unfold squaredError
  simp_rw [point, sum_add_distrib, ← sum_mul, hm, hx]
  ring

private theorem square_loss (G : Finset ℝ) (p : ℝ → ℝ) (x : ℝ)
    (hm : ∑ y ∈ G, p y = 1) (hx : ∑ y ∈ G, p y*y = x) :
    sharedSquare x - ∑ y ∈ G, p y*sharedSquare y = 8/9*squaredError G p x := by
  have point (y : ℝ) : p y*sharedSquare y + (8/9)*(p y*(y-x)^2) =
      (p y*y)*((16-16*x)/9) + p y*(8*x^2/9) := by unfold sharedSquare; ring
  have h := Finset.sum_congr (s₁ := G) rfl (fun y _ => point y)
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, hm, hx] at h
  unfold sharedSquare squaredError
  unfold sharedSquare at h
  linarith

/-- For any finite scalar grid and an adjacent pair bracketing the target mean,
the error has an exact nonnegative remainder. The only minimizing law is the
barycentric two-site distribution. The shared-phase squared readout loses exactly
eight ninths of the error. The final clauses establish feasibility and attainment. -/
theorem optimal_unbiased_gap (G : Finset ℝ) (p : ℝ → ℝ) (x a b : ℝ)
    (hab : a < b) (ha : a ∈ G) (hb : b ∈ G) (hgap : ∀ y ∈ G, y ≤ a ∨ b ≤ y)
    (hax : a ≤ x) (hxb : x ≤ b) (hp : ∀ y ∈ G, 0 ≤ p y)
    (hm : ∑ y ∈ G, p y = 1) (hx : ∑ y ∈ G, p y*y = x) :
    squaredError G p x = (x-a)*(b-x) + ∑ y ∈ G, p y*((y-a)*(y-b)) ∧
    (x-a)*(b-x) ≤ squaredError G p x ∧
    (squaredError G p x = (x-a)*(b-x) ↔ ∀ y ∈ G, p y = adjacent a b x y) ∧
    sharedSquare x - ∑ y ∈ G, p y*sharedSquare y = 8/9*squaredError G p x ∧
    (∀ y, 0 ≤ adjacent a b x y) ∧
    (∑ y ∈ G, adjacent a b x y) = 1 ∧ (∑ y ∈ G, adjacent a b x y*y) = x ∧
    squaredError G (adjacent a b x) x = (x-a)*(b-x) := by
  classical
  have hd : b-a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have A : 0 ≤ (b-x)/(b-a) := div_nonneg (sub_nonneg.mpr hxb) (sub_nonneg.mpr hab.le)
  have B : 0 ≤ (x-a)/(b-a) := div_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hab.le)
  have weigh (f : ℝ → ℝ) := two_sites G ha hb ((b-x)/(b-a)) ((x-a)/(b-a)) f
  change ∀ f : ℝ → ℝ, (∑ y ∈ G, adjacent a b x y*f y) =
    (b-x)/(b-a)*f a + (x-a)/(b-a)*f b at weigh
  have ach : squaredError G (adjacent a b x) x = (x-a)*(b-x) := by
    unfold squaredError
    rw [weigh]; field_simp; ring
  have pos (y : ℝ) (hy : y ∈ G) : 0 ≤ p y*((y-a)*(y-b)) := by
    apply mul_nonneg (hp y hy)
    rcases hgap y hy with l | r
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l) (sub_nonpos.mpr (l.trans hab.le))
    · exact mul_nonneg (sub_nonneg.mpr (hab.le.trans r)) (sub_nonneg.mpr r)
  have ident := residual_id G p a b x hm hx
  refine ⟨ident, by linarith [Finset.sum_nonneg pos], ?_, square_loss G p x hm hx, ?_, ?_, ?_, ach⟩
  · constructor
    · intro eq
      have z : ∑ y ∈ G, p y*((y-a)*(y-b)) = 0 := by linarith
      have terms := (Finset.sum_eq_zero_iff_of_nonneg pos).mp z
      have off (y : ℝ) (hy : y ∈ G) (hya : y ≠ a) (hyb : y ≠ b) : p y = 0 :=
        (mul_eq_zero.mp (terms y hy)).resolve_right
          (mul_ne_zero (sub_ne_zero.mpr hya) (sub_ne_zero.mpr hyb))
      have splitw (y : ℝ) (hy : y ∈ G) : p y =
          (if y = a then p a else 0) + (if y = b then p b else 0) := by
        by_cases ea : y = a <;> by_cases eb : y = b <;> simp_all
      have collapse (f : ℝ → ℝ) : (∑ y ∈ G, p y*f y) = p a*f a + p b*f b := by
        rw [← two_sites G ha hb (p a) (p b) f]
        exact Finset.sum_congr rfl fun y hy => congrArg (· * f y) (splitw y hy)
      have weights : p a + p b = 1 := by simpa [hm] using (collapse (fun _ => 1)).symm
      have mean : p a*a + p b*b = x := by simpa [hx] using (collapse id).symm
      have left : p a = (b-x)/(b-a) := (eq_div_iff hd).2 (by nlinarith [congrArg (· * b) weights])
      have right : p b = (x-a)/(b-a) := (eq_div_iff hd).2 (by nlinarith [congrArg (· * a) weights])
      intro y hy
      simpa only [adjacent, ← left, ← right] using splitw y hy
    · intro law
      exact (Finset.sum_congr rfl (fun y hy => congrArg (· * (y-x)^2) (law y hy))).trans ach
  · intro y
    unfold adjacent
    split <;> split <;> linarith
  · simpa using (weigh (fun _ => 1)).trans (by field_simp; ring)
  · simpa using (weigh id).trans (by dsimp; field_simp; ring)

end D5.S3.Topology.Measures.UnbiasedGapVariance
