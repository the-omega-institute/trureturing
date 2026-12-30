/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersLargerShapeSlope
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersLargerShapeSlope
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Literal complementary centered profiles force the larger neighbor shape slope negative. -/
import D5.S3.Quantum.FourierCircuit.Axial.KramersAnchorShapeElimination
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
set_option autoImplicit false
namespace D5.S3.Quantum.FourierCircuit.Axial.KramersLargerShapeSlope

private theorem one_positive_bound (x y z n : ℝ) (hx : 0 ≤ x)
    (hn : x ≤ n) (hs : x + y + z = 0) :
    x * y * z ≤ n ^ 3 / 4 := by
  have hp : 4 * (y * z) ≤ x ^ 2 := by
    nlinarith [sq_nonneg (y - z), show x ^ 2 = (y + z) ^ 2 by
      rw [show x = -(y + z) by linarith]; ring]
  have hp' := mul_le_mul_of_nonneg_left hp hx
  have hnn : 0 ≤ n := le_trans hx hn
  have hcube : x ^ 3 ≤ n ^ 3 := by
    have h := mul_nonneg (sub_nonneg.mpr hn)
      (add_nonneg (add_nonneg (sq_nonneg n) (mul_nonneg hnn hx)) (sq_nonneg x))
    nlinarith
  nlinarith

/-- The literal centered mass triple bounds its positive skew by the
cube of the remaining support margin. -/
theorem centered_support_skew_upper (x y z n : ℝ) (hn : 0 ≤ n)
    (hx : x ≤ n) (hy : y ≤ n) (hz : z ≤ n) (hs : x + y + z = 0) :
    x * y * z ≤ n ^ 3 / 4 := by
  have hn3 : 0 ≤ n ^ 3 / 4 := by positivity
  by_cases h0 : 0 ≤ x <;> by_cases h1 : 0 ≤ y <;> by_cases h2 : 0 ≤ z
  · have : x = 0 := by linarith
    simp [this, hn3]
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h0 h1) (by linarith)) hn3
  · have h : x * y * z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos h0 (by linarith)) h2
    exact le_trans h hn3
  · exact one_positive_bound x y z n h0 hx hs
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) h1) h2) hn3
  · have h := one_positive_bound y x z n h1 hy (by linarith)
    rw [mul_comm y x] at h
    exact h
  · have h := one_positive_bound z x y n h2 hz (by linarith)
    linarith only [h, show z * x * y = x * y * z by ring]
  · exfalso; linarith

private theorem heron_deriv_neg (u v mu : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hdisc : 0 < v ^ 3 / 2 - 27 * mu ^ 2) :
    -u ^ 2 + 6 * u * mu / v - v / 6 < 0 := by
  let r := Real.sqrt (v / 6)
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hrsq : r ^ 2 = v / 6 := Real.sq_sqrt (by linarith)
  have hbound : (6 * mu) ^ 2 < (2 * v * r) ^ 2 := by
    have h : (2 * v * r) ^ 2 = 4 * v ^ 2 * (v / 6) := by
      calc
        _ = 4 * v ^ 2 * r ^ 2 := by ring
        _ = _ := by rw [hrsq]
    rw [h]
    nlinarith only [hdisc]
  have hbound' : 6 * mu < 2 * v * r := by
    by_contra! h
    have hp : 0 < 2 * v * r := by positivity
    have hm := mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 6 * mu + 2 * v * r)
    nlinarith only [hm, hbound]
  have hdiv : 6 * mu / v < 2 * r := by
    apply (div_lt_iff₀ hv).2
    linarith only [hbound', show 2 * v * r = 2 * r * v by ring]
  have hmul := mul_lt_mul_of_pos_left hdiv hu
  have hrewrite : u * (6 * mu / v) = 6 * u * mu / v := by ring
  rw [hrewrite] at hmul
  nlinarith only [hmul, hrsq, sq_nonneg (u - r)]

def heronA (m v mu : ℝ) : ℝ := m ^ 4 - m ^ 2 * v + 4 * m * mu - v ^ 2 / 12
def heronB (m v mu : ℝ) : ℝ := (1 - m) ^ 4 - (1 - m) ^ 2 * v -
  4 * (1 - m) * mu - v ^ 2 / 12
def derivA (m v mu : ℝ) : ℝ := -m ^ 2 + 6 * m * mu / v - v / 6
def derivB (m v mu : ℝ) : ℝ := -(1 - m) ^ 2 - 6 * (1 - m) * mu / v - v / 6
def largerShapeSlope (a m v mu : ℝ) : ℝ :=
  let f := Real.sqrt (heronA m v mu)
  let g := Real.sqrt (heronB m v mu)
  let L := f + g
  let dL := derivA m v mu / (2 * f) + derivB m v mu / (2 * g)
  (3 * a / (2 * v ^ 2)) * ((2 * m - 1) ^ 2 - L * (L - 2 * v * dL))

/-- Exact negativity of the larger-other-anchor variance derivative for
the actual positive centered mass chart, with the two strict Heron gates. -/
theorem larger_shape_slope_neg (a m v mu x y z : ℝ)
    (ha : 0 < a) (hm : 1 / 2 ≤ m) (hm' : m < 1)
    (hv : 0 < v) (hs : x + y + z = 0)
    (hmu : mu = x * y * z)
    (hxs : x ≤ 1 - m) (hys : y ≤ 1 - m) (hzs : z ≤ 1 - m)
    (hdisc : 0 < v ^ 3 / 2 - 27 * mu ^ 2)
    (hA : 0 < heronA m v mu) (hB : 0 < heronB m v mu) :
    largerShapeSlope a m v mu < 0 := by
  let f := Real.sqrt (heronA m v mu)
  let g := Real.sqrt (heronB m v mu)
  have hf : 0 < f := Real.sqrt_pos.2 hA
  have hg : 0 < g := Real.sqrt_pos.2 hB
  have hf2 : f ^ 2 = heronA m v mu := Real.sq_sqrt (le_of_lt hA)
  have hg2 : g ^ 2 = heronB m v mu := Real.sq_sqrt (le_of_lt hB)
  have had : derivA m v mu < 0 := heron_deriv_neg m v mu (by linarith) hv hdisc
  have hbd : derivB m v mu < 0 := by
    have h := heron_deriv_neg (1 - m) v (-mu) (by linarith) hv (by nlinarith)
    unfold derivB
    linarith only [h, show 6 * (1 - m) * (-mu) / v =
      -(6 * (1 - m) * mu / v) by ring]
  have hmu' : mu ≤ (1 - m) ^ 3 / 4 := by
    rw [hmu]
    exact centered_support_skew_upper x y z (1 - m) (by linarith) hxs hys hzs hs
  have hm4 : (2 * m - 1) ^ 2 + 2 * m * mu < m ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_left hmu' (by linarith : 0 ≤ 2 * m)
    have hn : 0 < 1 - m := by linarith
    have hmn : 0 < m := by linarith
    have hbase : 0 ≤ m ^ 2 - m * (1 - m) := by
      have h := mul_nonneg (le_of_lt hmn) (show 0 ≤ m - (1 - m) by linarith)
      nlinarith only [h]
    have hpos : 0 < (1 - m) ^ 2 *
        (m ^ 2 + (2 * m - 1) - m * (1 - m) / 2) := by
      apply mul_pos (sq_pos_of_pos hn)
      have h := mul_pos hmn hn
      nlinarith only [h, hbase, hm]
    nlinarith only [hpos, hmul]
  have hAeq : heronA m v mu - v * derivA m v mu =
      m ^ 4 - 2 * m * mu + v ^ 2 / 12 := by
    unfold heronA derivA
    field_simp
    ring
  have hAgap : (2 * m - 1) ^ 2 < heronA m v mu - v * derivA m v mu := by
    rw [hAeq]
    nlinarith only [hm4, sq_nonneg v]
  have hBpos : 0 < heronB m v mu - v * derivB m v mu := by
    have hn := mul_neg_of_pos_of_neg hv hbd
    linarith
  have hApos : 0 < heronA m v mu - v * derivA m v mu := by
    nlinarith only [hAgap, sq_nonneg (2 * m - 1)]
  have hL : 0 < f + g := add_pos hf hg
  have hterm :
      (f + g) * (f + g - 2 * v *
          (derivA m v mu / (2 * f) + derivB m v mu / (2 * g))) =
      (f + g) * ((heronA m v mu - v * derivA m v mu) / f +
        (heronB m v mu - v * derivB m v mu) / g) := by
    rw [← hf2, ← hg2]
    field_simp
    ring
  have h1 : 0 < g * ((heronA m v mu - v * derivA m v mu) / f) :=
    mul_pos hg (div_pos hApos hf)
  have h2 : 0 < (f + g) * ((heronB m v mu - v * derivB m v mu) / g) :=
    mul_pos hL (div_pos hBpos hg)
  have h3 : (f + g) * ((heronA m v mu - v * derivA m v mu) / f +
        (heronB m v mu - v * derivB m v mu) / g) =
      heronA m v mu - v * derivA m v mu +
        g * ((heronA m v mu - v * derivA m v mu) / f) +
        (f + g) * ((heronB m v mu - v * derivB m v mu) / g) := by
    field_simp
  have hneg : (2 * m - 1) ^ 2 -
      (f + g) * (f + g - 2 * v *
        (derivA m v mu / (2 * f) + derivB m v mu / (2 * g))) < 0 := by
    rw [hterm, h3]
    linarith
  unfold largerShapeSlope
  change (3 * a / (2 * v ^ 2)) * ((2 * m - 1) ^ 2 -
    (f + g) * (f + g - 2 * v *
      (derivA m v mu / (2 * f) + derivB m v mu / (2 * g)))) < 0
  exact mul_neg_of_pos_of_neg (by positivity) hneg


open KramersAnchorShapeElimination in
/-- The derivative sign on the literal protected component profile,
in the mean-at-least-one-half representative. -/
theorem actual_component_larger_shape_slope_neg (p : Fin 3 → ℂ) (h : ℝ)
    (hh : 0 < h) (hm : 1 / 2 ≤ profileMean p) (hm' : profileMean p < 1)
    (hsupport : ∀ i, Complex.normSq (p i) ≤ 1)
    (hdisc : 0 < (profileVariance p) ^ 3 / 2 - 27 * (profileSkew p) ^ 2)
    (hA : 0 < heronA (profileMean p) (profileVariance p) (profileSkew p))
    (hB : 0 < heronB (profileMean p) (profileVariance p) (profileSkew p)) :
    largerShapeSlope (profileVariance p / h) (profileMean p)
        (profileVariance p) (profileSkew p) < 0 := by
  have hv : 0 < profileVariance p := by
    have hn : 0 ≤ profileVariance p := by unfold profileVariance; positivity
    by_contra! h
    have he : profileVariance p = 0 := le_antisymm h hn
    rw [he] at hdisc
    nlinarith only [hdisc, sq_nonneg (profileSkew p)]
  let x := Complex.normSq (p 0) - profileMean p
  let y := Complex.normSq (p 1) - profileMean p
  let z := Complex.normSq (p 2) - profileMean p
  have hsum : x + y + z = 0 := by
    dsimp [x, y, z, profileMean]
    ring
  have hsk : profileSkew p = x * y * z := rfl
  exact larger_shape_slope_neg (profileVariance p / h) (profileMean p)
    (profileVariance p) (profileSkew p) x y z
    (div_pos hv hh) hm hm' hv hsum hsk
    (by dsimp [x]; linarith [hsupport 0])
    (by dsimp [y]; linarith [hsupport 1])
    (by dsimp [z]; linarith [hsupport 2]) hdisc hA hB


private theorem slope_complement (a m v mu : ℝ) :
    largerShapeSlope a (1 - m) v (-mu) = largerShapeSlope a m v mu := by
  have ha : heronA (1 - m) v (-mu) = heronB m v mu := by
    unfold heronA heronB
    ring
  have hb : heronB (1 - m) v (-mu) = heronA m v mu := by
    unfold heronA heronB
    ring
  have hda : derivA (1 - m) v (-mu) = derivB m v mu := by
    unfold derivA derivB
    ring
  have hdb : derivB (1 - m) v (-mu) = derivA m v mu := by
    unfold derivA derivB
    ring
  unfold largerShapeSlope
  dsimp only
  rw [ha, hb, hda, hdb]
  ring

open KramersAnchorShapeElimination in
/-- Actual complementary complex rows remove the mean-sign chart
restriction, using protected centered profile definitions. -/
theorem actual_complementary_larger_shape_slope_neg (p q : Fin 3 → ℂ) (h : ℝ)
    (hh : 0 < h) (hm0 : 0 < profileMean p) (hm1 : profileMean p < 1)
    (hu : ∀ i, Complex.normSq (p i) + Complex.normSq (q i) = 1)
    (hdisc : 0 < (profileVariance p) ^ 3 / 2 - 27 * (profileSkew p) ^ 2)
    (hA : 0 < heronA (profileMean p) (profileVariance p) (profileSkew p))
    (hB : 0 < heronB (profileMean p) (profileVariance p) (profileSkew p)) :
    largerShapeSlope (profileVariance p / h) (profileMean p)
        (profileVariance p) (profileSkew p) < 0 := by
  have hp : ∀ i, Complex.normSq (p i) ≤ 1 := fun i =>
    by linarith [hu i, Complex.normSq_nonneg (q i)]
  by_cases hm : 1 / 2 ≤ profileMean p
  · exact actual_component_larger_shape_slope_neg p h hh hm hm1 hp hdisc hA hB
  · have hq : ∀ i, Complex.normSq (q i) ≤ 1 := fun i =>
      by linarith [hu i, Complex.normSq_nonneg (p i)]
    have h0 : Complex.normSq (q 0) = 1 - Complex.normSq (p 0) := by linarith [hu 0]
    have h1 : Complex.normSq (q 1) = 1 - Complex.normSq (p 1) := by linarith [hu 1]
    have h2 : Complex.normSq (q 2) = 1 - Complex.normSq (p 2) := by linarith [hu 2]
    have hm' : profileMean q = 1 - profileMean p := by
      unfold profileMean
      rw [h0, h1, h2]
      ring
    have hv' : profileVariance q = profileVariance p := by
      unfold profileVariance
      rw [h0, h1, h2, hm']
      ring
    have hsk' : profileSkew q = -profileSkew p := by
      unfold profileSkew
      rw [h0, h1, h2, hm']
      ring
    have hd' : 0 < (profileVariance q) ^ 3 / 2 - 27 * (profileSkew q) ^ 2 := by
      rw [hv', hsk']
      simpa using hdisc
    have ha' : 0 < heronA (profileMean q) (profileVariance q) (profileSkew q) := by
      rw [hm', hv', hsk']
      unfold heronA
      unfold heronB at hB
      linarith only [hB, show
        (1 - profileMean p) ^ 4 - (1 - profileMean p) ^ 2 * profileVariance p +
          4 * (1 - profileMean p) * (-profileSkew p) - profileVariance p ^ 2 / 12 =
        (1 - profileMean p) ^ 4 - (1 - profileMean p) ^ 2 * profileVariance p -
          4 * (1 - profileMean p) * profileSkew p - profileVariance p ^ 2 / 12 by ring]
    have hb' : 0 < heronB (profileMean q) (profileVariance q) (profileSkew q) := by
      rw [hm', hv', hsk']
      have hEq : heronB (1 - profileMean p) (profileVariance p) (-profileSkew p) =
          heronA (profileMean p) (profileVariance p) (profileSkew p) := by
        unfold heronA heronB
        ring
      rw [hEq]
      exact hA
    have hs := actual_component_larger_shape_slope_neg q h hh
      (by rw [hm']; linarith) (by rw [hm']; linarith) hq hd' ha' hb'
    rw [hm', hv', hsk', slope_complement] at hs
    exact hs

#print axioms actual_complementary_larger_shape_slope_neg

#print axioms actual_component_larger_shape_slope_neg

#print axioms centered_support_skew_upper
#print axioms larger_shape_slope_neg

end D5.S3.Quantum.FourierCircuit.Axial.KramersLargerShapeSlope
