/- GID: D5/S3/Quantum/Analysis/NullConeGravity/TwoQuadraticWickCost
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/TwoQuadraticWickCost
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two positive canonical quadratics have a sharp joint centered Wick cost after whitening. -/

module

public import D5.S3.Quantum.Analysis.NullConeGravity.TwoClockWickCost
import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.TwoQuadraticWickCost

/-- Centered joint cost for matrices with diagonals (√g, √g) and (u, v). -/
noncomputable def cost (c g u v x y z : ℝ) : ℝ :=
  (c^2 / 2) * ((g + u^2)*x^2 + (g + v^2)*y^2 + 2*(g + u*v)*z^2) -
    c^2*(g + u*v)

/-- Invariant value of the minimum in the whitened coordinates. -/
noncomputable def minimum (c g u v : ℝ) : ℝ :=
  c^2 * (Real.sqrt ((g - u*v)^2 + g*(u+v)^2) - (g + u*v))

/-- The minimizing normalized covariance ratios. -/
def optimal (g u v x y z : ℝ) : Prop :=
  z = 0 ∧ x*y = 1 ∧ (g + u^2)*x^2 = (g + v^2)*y^2

private theorem radicand (g u v : ℝ) :
    (g - u*v)^2 + g*(u+v)^2 = (g + u^2)*(g + v^2) := by
  ring

private theorem gap
    {c g u v x y z a b : ℝ} (ha : a^2 = g + u^2) (hb : b^2 = g + v^2)
    (hab : 0 ≤ a*b) :
    cost c g u v x y z - minimum c g u v =
      c^2 * ((a*x - b*y)^2 / 2 + (a*b)*(x*y - 1) + (g+u*v)*z^2) := by
  unfold cost minimum
  have hsqrt : Real.sqrt (a^2*b^2) = a*b := by rw [← mul_pow, Real.sqrt_sq hab]
  rw [radicand, ← ha, ← hb, hsqrt]
  ring

private theorem lower_and_equality
    {c g u v x y z : ℝ} (hc : 0 < c) (hg : 0 < g) (hu : 0 < u) (hv : 0 < v)
    (h : TwoClockWickCost.compatible 2 x y z) :
    minimum c g u v ≤ cost c g u v x y z ∧
      (cost c g u v x y z = minimum c g u v ↔ optimal g u v x y z) := by
  let a := Real.sqrt (g + u^2)
  let b := Real.sqrt (g + v^2)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hsqa : a^2 = g + u^2 := Real.sq_sqrt (by positivity)
  have hsqb : b^2 = g + v^2 := Real.sq_sqrt (by positivity)
  have hgap := gap (c := c) (x := x) (y := y) (z := z)
    hsqa hsqb (mul_nonneg ha.le hb.le)
  have hdet := h.2.2
  norm_num at hdet
  have hs1 : 0 ≤ (a*x - b*y)^2 / 2 := by positivity
  have hs2 : 0 ≤ (a*b)*(x*y - 1) :=
    mul_nonneg (mul_nonneg ha.le hb.le) (by nlinarith [sq_nonneg z])
  have hs3 : 0 ≤ (g+u*v)*z^2 := by positivity
  constructor
  · apply sub_nonneg.mp
    rw [hgap]
    exact mul_nonneg (sq_nonneg c) (add_nonneg (add_nonneg hs1 hs2) hs3)
  · constructor
    · intro he
      have ht : (a*x - b*y)^2 / 2 + (a*b)*(x*y - 1) + (g+u*v)*z^2 = 0 := by
        rw [he, sub_self] at hgap
        exact (mul_eq_zero.mp hgap.symm).resolve_left (by positivity : c^2 ≠ 0)
      have hzprod : (g+u*v)*z^2 = 0 := by linarith
      have hz2 := (mul_eq_zero.mp hzprod).resolve_left (by positivity : g+u*v ≠ 0)
      have hz : z = 0 := by simpa using hz2
      have hxyprod : (a*b)*(x*y - 1) = 0 := by linarith
      have hxy := (mul_eq_zero.mp hxyprod).resolve_left (by positivity : a*b ≠ 0)
      have hdiff : (a*x-b*y)^2 = 0 := by linarith
      have heq : a*x - b*y = 0 := by simpa using hdiff
      have hbalance : a*x = b*y := sub_eq_zero.mp heq
      refine ⟨hz, sub_eq_zero.mp hxy, ?_⟩
      calc
        (g+u^2)*x^2 = (a*x)^2 := by rw [← hsqa, mul_pow]
        _ = (b*y)^2 := congrArg (fun w : ℝ => w^2) hbalance
        _ = (g+v^2)*y^2 := by rw [mul_pow, hsqb]
    · rintro ⟨rfl,hxy,hbal⟩
      have hbalsq : (a*x)^2 = (b*y)^2 := by
        simpa [mul_pow, hsqa, hsqb] using hbal
      have hbalexact : a*x = b*y := by
        have hx := mul_nonneg ha.le h.1
        have hy := mul_nonneg hb.le h.2.1
        simpa only [Real.sqrt_sq hx, Real.sqrt_sq hy] using congrArg Real.sqrt hbalsq
      rw [hxy, hbalexact] at hgap
      simp at hgap
      exact sub_eq_zero.mp hgap

private theorem attains {c g u v : ℝ}
    (hc : 0 < c) (hg : 0 < g) (hu : 0 < u) (hv : 0 < v) :
    ∃ x y z : ℝ, TwoClockWickCost.compatible 2 x y z ∧
      cost c g u v x y z = minimum c g u v := by
  let a := Real.sqrt (g + u^2)
  let b := Real.sqrt (g + v^2)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hsqa : a^2 = g + u^2 := Real.sq_sqrt (by positivity)
  have hsqb : b^2 = g + v^2 := Real.sq_sqrt (by positivity)
  let x := Real.sqrt (b/a)
  have hx : 0 < x := Real.sqrt_pos.2 (div_pos hb ha)
  have hxsq : x^2 = b/a := Real.sq_sqrt (div_nonneg hb.le ha.le)
  let y := 1/x
  have hy : 0 < y := by dsimp [y]; positivity
  have hxy : x*y = 1 := by dsimp [y]; field_simp
  have hax : a*x^2 = b := by rw [hxsq]; field_simp
  have hbalance : a*x = b*y := by
    dsimp [y]
    rw [mul_one_div]
    apply (eq_div_iff (ne_of_gt hx)).2
    rw [mul_assoc, ← pow_two, hax]
  have hbal : (g+u^2)*x^2 = (g+v^2)*y^2 := by
    calc
      (g+u^2)*x^2 = (a*x)^2 := by rw [← hsqa, mul_pow]
      _ = (b*y)^2 := congrArg (fun w : ℝ => w^2) hbalance
      _ = (g+v^2)*y^2 := by rw [mul_pow, hsqb]
  have h : TwoClockWickCost.compatible 2 x y 0 := ⟨hx.le, hy.le, by norm_num [hxy]⟩
  exact ⟨x,y,0,h,(lower_and_equality hc hg hu hv h).2.mpr ⟨rfl,hxy,hbal⟩⟩

private theorem minimum_zero
    {c g u v : ℝ} (hc : 0 < c) (hg : 0 < g) (hu : 0 < u) (hv : 0 < v) :
    minimum c g u v = 0 ↔ u = v := by
  have hpos : 0 ≤ g+u*v := by positivity
  unfold minimum
  constructor
  · intro hzero
    have hdiff := (mul_eq_zero.mp hzero).resolve_left (by positivity : c^2 ≠ 0)
    have hr := congrArg (fun x : ℝ => x^2) (sub_eq_zero.mp hdiff)
    change (Real.sqrt ((g-u*v)^2 + g*(u+v)^2))^2 = (g+u*v)^2 at hr
    rw [Real.sq_sqrt (by positivity)] at hr
    have hid : (g - u*v)^2 + g*(u+v)^2 - (g+u*v)^2 = g*(u-v)^2 := by ring
    rw [hr, sub_self] at hid
    have hz := (mul_eq_zero.mp hid.symm).resolve_left (ne_of_gt hg)
    exact sub_eq_zero.mp (by simpa using hz)
  · rintro rfl
    have hr : (g-u*u)^2 + g*(u+u)^2 = (g+u*u)^2 := by ring
    rw [hr, Real.sqrt_sq hpos, sub_self, mul_zero]

/-- Exact centered cost, equality and attainment for two positive quadratics after whitening. -/
theorem two_quadratic_cost :
    let law : ℝ → ℝ → ℝ → Prop := TwoClockWickCost.compatible 2
    ∀ (c g u v : ℝ), 0 < c → 0 < g → 0 < u → 0 < v →
      (∀ (x y z : ℝ), law x y z →
        minimum c g u v ≤ cost c g u v x y z ∧
        (cost c g u v x y z = minimum c g u v ↔ optimal g u v x y z)) ∧
      (∃ x y z : ℝ, law x y z ∧ cost c g u v x y z = minimum c g u v) ∧
      (minimum c g u v = 0 ↔ u = v) := by
  dsimp only
  intro c g u v hc hg hu hv
  exact ⟨fun _ _ _ h => lower_and_equality hc hg hu hv h,
    attains hc hg hu hv, minimum_zero hc hg hu hv⟩

end D5.S3.Quantum.Analysis.NullConeGravity.TwoQuadraticWickCost
