/- GID: D5/S3/Quantum/Entanglement/BellDiagonalCHSH/DiskTriangle
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/BellDiagonalCHSH/DiskTriangle
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Product Lebesgue area of a right triangle clipped by a disk. -/

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! Exact section integrals for a triangle and a disk. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Entanglement.BellDiagonalCHSH

open Set MeasureTheory
open scoped ENNReal

/-- The portion between the horizontal axis and the graph of a height on an interval. -/
def underGraph (a b : ℝ) (height : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc 0 (height p.1)}

theorem measurableSet_underGraph {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    MeasurableSet (underGraph a b f) :=
  measurableSet_Icc.preimage measurable_fst |>.inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hf.measurable.comp measurable_fst)))

/-- Cavalieri's formula, derived from the product measure and the lengths of its sections. -/
theorem volume_underGraph {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Continuous f) (hn : ∀ x ∈ Icc a b, 0 ≤ f x) :
    volume (underGraph a b f) = ENNReal.ofReal (∫ x in a..b, f x) := by
  change ((volume : Measure ℝ).prod volume) (underGraph a b f) = _
  rw [Measure.prod_apply (measurableSet_underGraph hf)]
  have sections (x : ℝ) :
      (volume : Measure ℝ) ((fun y : ℝ => (x, y)) ⁻¹' underGraph a b f) =
        (Icc a b).indicator (fun t => ENNReal.ofReal (f t)) x := by
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx]
      have he : (fun y : ℝ => (x, y)) ⁻¹' underGraph a b f = Icc 0 (f x) := by
        ext y
        change (x ∈ Icc a b ∧ y ∈ Icc 0 (f x)) ↔ _
        simp [hx]
      rw [he, Real.volume_Icc, sub_zero]
    · rw [indicator_of_notMem hx]
      have he : (fun y : ℝ => (x, y)) ⁻¹' underGraph a b f = ∅ := by
        ext y
        change (x ∈ Icc a b ∧ y ∈ Icc 0 (f x)) ↔ y ∈ (∅ : Set ℝ)
        simp [hx]
      rw [he, measure_empty]
  simp_rw [sections]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]
  · exact hf.integrableOn_Icc
  · exact (ae_restrict_mem measurableSet_Icc).mono hn

/-- The right triangle with left endpoint `(a,0)` and upper side of slope `s`. -/
def triangle (a b s : ℝ) : Set (ℝ × ℝ) :=
  underGraph a b (fun x => s * (x - a))

/-- A closed disk described by its squared-radius bound. -/
def disk (r : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2}

private theorem continuous_line (a s : ℝ) : Continuous (fun x : ℝ => s * (x - a)) :=
  continuous_const.mul (continuous_id.sub continuous_const)

private theorem integral_line {a b s : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, s * (x - a) = s / 2 * (b - a) ^ 2 := by
  convert intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (show Continuous (fun x : ℝ => s / 2 * (x - a) ^ 2) by fun_prop).continuousOn
    (fun x _ => ?_) ((continuous_line a s).intervalIntegrable a b) using 1
  · ring
  · have hd := (((hasDerivAt_id x).sub_const a).pow 2).const_mul (s / 2)
    change HasDerivAt (fun y : ℝ => s / 2 * (y - a) ^ 2) _ x at hd
    convert hd using 1
    simp only [id, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring

theorem volume_triangle {a b s : ℝ} (hab : a ≤ b) (hs : 0 ≤ s) :
    volume (triangle a b s) = ENNReal.ofReal (s / 2 * (b - a) ^ 2) := by
  rw [triangle, volume_underGraph hab (continuous_line a s), integral_line hab]
  exact fun x hx => mul_nonneg hs (sub_nonneg.mpr hx.1)

/-- The height of the upper semicircle. -/
noncomputable def arc (r x : ℝ) : ℝ := Real.sqrt (r ^ 2 - x ^ 2)

/-- A primitive for the upper semicircle on the closed right half-radius interval. -/
noncomputable def arcPrimitive (r x : ℝ) : ℝ :=
  (x * arc r x + r ^ 2 * Real.arcsin (x / r)) / 2

private theorem continuous_arc (r : ℝ) : Continuous (arc r) := by
  unfold arc
  fun_prop

private theorem hasDerivAt_arcPrimitive {r x : ℝ} (hx : 0 < x) (hxr : x < r) :
    HasDerivAt (arcPrimitive r) (arc r x) x := by
  have hr : 0 < r := hx.trans hxr
  have hd : 0 < r ^ 2 - x ^ 2 := by nlinarith
  have ha : 0 < arc r x := Real.sqrt_pos.2 hd
  have ha2 : arc r x ^ 2 = r ^ 2 - x ^ 2 := Real.sq_sqrt hd.le
  have hratio : x / r < 1 := (div_lt_one hr).2 hxr
  have hnratio : -1 < x / r := by linarith [div_pos hx hr]
  have hsqrt : Real.sqrt (1 - (x / r) ^ 2) = arc r x / r := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by nlinarith), div_pow, div_pow, ha2]
    field_simp
  have hrad := ((hasDerivAt_id x).pow 2).const_sub (r ^ 2)
  have hroot := (Real.hasDerivAt_sqrt hd.ne').comp x hrad
  have hang := (Real.hasDerivAt_arcsin hnratio.ne' hratio.ne).comp x
    ((hasDerivAt_id x).div_const r)
  have h := (((hasDerivAt_id x).mul hroot).add (hang.const_mul (r ^ 2))).div_const 2
  change HasDerivAt (arcPrimitive r) _ x at h
  change HasDerivAt (arcPrimitive r)
    ((1 * arc r x + x * (1 / (2 * arc r x) * -(2 * x ^ (2 - 1) * 1)) +
      r ^ 2 * (1 / Real.sqrt (1 - (x / r) ^ 2) * (1 / r))) / 2) x at h
  simp only [hsqrt, one_mul, mul_one, Nat.reduceSub, pow_one] at h
  convert h using 1
  field_simp
  nlinarith

theorem integral_arc {a b r : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    ∫ x in a..b, arc r x = arcPrimitive r b - arcPrimitive r a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab ?_ ?_
    ((continuous_arc r).intervalIntegrable a b)
  · apply Continuous.continuousOn
    unfold arcPrimitive arc
    fun_prop
  · exact fun x hx => hasDerivAt_arcPrimitive (ha.trans_lt hx.1) (hx.2.trans_le hb)


/-- Abscissa where the upper side meets the circle, when the radius exceeds the left endpoint. -/
noncomputable def crossing (a s r : ℝ) : ℝ :=
  (s ^ 2 * a + Real.sqrt ((1 + s ^ 2) * r ^ 2 - s ^ 2 * a ^ 2)) / (1 + s ^ 2)

private theorem radial_mono {a s x y : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) (hxy : x < y) :
    x ^ 2 + (s * (x - a)) ^ 2 < y ^ 2 + (s * (y - a)) ^ 2 := by
  have h : x ^ 2 < y ^ 2 := (sq_lt_sq₀ (ha.trans hx) (by linarith)).2 hxy
  have h' : (x - a) ^ 2 ≤ (y - a) ^ 2 :=
    (sq_le_sq₀ (by linarith) (by linarith)).2 (by linarith)
  nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr h')]

/-- The intersection is a line segment followed by a circular arc in the section integral. -/
theorem volume_triangle_inter_disk {a b s r : ℝ} (ha : 0 ≤ a) (hs : 0 < s)
    (har : a < r) (hab : a < b) (hr : r ^ 2 < b ^ 2 + (s * (b - a)) ^ 2) :
    volume.real (triangle a b s ∩ disk r) =
      s / 2 * (crossing a s r - a) ^ 2 +
        arcPrimitive r (min b r) - arcPrimitive r (crossing a s r) := by
  let k := crossing a s r
  let m := min b r
  have hm : a < m := lt_min hab har
  have hrr : a ^ 2 < r ^ 2 := (sq_lt_sq₀ ha (ha.trans har.le)).2 har
  have hD : a ^ 2 < (1 + s ^ 2) * r ^ 2 - s ^ 2 * a ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hrr.le)]
  have hd : 0 ≤ (1 + s ^ 2) * r ^ 2 - s ^ 2 * a ^ 2 := (sq_nonneg a).trans hD.le
  have hsqrt := Real.sq_sqrt hd
  have hsqrt' : a < Real.sqrt ((1 + s ^ 2) * r ^ 2 - s ^ 2 * a ^ 2) :=
    (sq_lt_sq₀ ha (Real.sqrt_nonneg _)).1 (by rw [hsqrt]; exact hD)
  have hden : 0 < 1 + s ^ 2 := by positivity
  have hak : a < k := by
    exact (lt_div_iff₀ hden).2 (by nlinarith)
  have hkeq : k ^ 2 + (s * (k - a)) ^ 2 = r ^ 2 := by
    have he : (1 + s ^ 2) * k - s ^ 2 * a =
        Real.sqrt ((1 + s ^ 2) * r ^ 2 - s ^ 2 * a ^ 2) := by
      dsimp [k, crossing]
      field_simp
      ring
    apply (mul_right_inj' hden.ne').mp
    calc
      (1 + s ^ 2) * (k ^ 2 + (s * (k - a)) ^ 2) =
          ((1 + s ^ 2) * k - s ^ 2 * a) ^ 2 + s ^ 2 * a ^ 2 := by ring
      _ = (1 + s ^ 2) * r ^ 2 := by rw [he, hsqrt]; ring
  have hkb : k < b := by
    by_contra! h
    rcases h.eq_or_lt with he | he
    · have heq : b ^ 2 + (s * (b - a)) ^ 2 = r ^ 2 := he ▸ hkeq
      exact hr.ne heq.symm
    · linarith [radial_mono (s := s) ha hab.le he]
  have hkr : k < r := by
    have hk : 0 ≤ k := ha.trans hak.le
    apply (sq_lt_sq₀ hk (ha.trans har.le)).mp
    have hh : 0 < s * (k - a) := mul_pos hs (sub_pos.mpr hak)
    nlinarith [sq_pos_of_pos hh]
  have hkm : k < m := lt_min hkb hkr
  let f := fun x : ℝ => min (s * (x - a)) (arc r x)
  have hf : Continuous f := (continuous_line a s).min (continuous_arc r)
  have hset : triangle a b s ∩ disk r = underGraph a m f := by
    ext ⟨x,y⟩
    change ((a ≤ x ∧ x ≤ b) ∧ 0 ≤ y ∧ y ≤ s * (x - a)) ∧
      x ^ 2 + y ^ 2 ≤ r ^ 2 ↔
      (a ≤ x ∧ x ≤ m) ∧ 0 ≤ y ∧ y ≤ f x
    constructor
    · rintro ⟨⟨⟨hax, hxb⟩, hy, hyl⟩, hxy⟩
      have hxr : x ≤ r := (sq_le_sq₀ (ha.trans hax) (ha.trans har.le)).1 (by nlinarith)
      have hh : y ≤ arc r x := by
        apply (sq_le_sq₀ hy (Real.sqrt_nonneg _)).1
        change _ ≤ (Real.sqrt (r ^ 2 - x ^ 2)) ^ 2
        rw [Real.sq_sqrt (by linarith [sq_nonneg y])]
        linarith
      exact ⟨⟨hax, le_min hxb hxr⟩, hy, le_min hyl hh⟩
    · rintro ⟨⟨hax, hxm⟩, hy, hyf⟩
      have hxr := hxm.trans (min_le_right b r)
      have hsq := (sq_le_sq₀ (ha.trans hax) (ha.trans har.le)).2 hxr
      have hy' := (sq_le_sq₀ hy (Real.sqrt_nonneg _)).2
        (hyf.trans (min_le_right (s * (x - a)) (arc r x)))
      change y ^ 2 ≤ (Real.sqrt (r ^ 2 - x ^ 2)) ^ 2 at hy'
      rw [Real.sq_sqrt (sub_nonneg.mpr hsq)] at hy'
      exact ⟨⟨⟨hax, hxm.trans (min_le_left b r)⟩, hy, hyf.trans (min_le_left _ _)⟩,
        by linarith⟩
  have hline (x : ℝ) (hx : x ∈ Icc a k) : f x = s * (x - a) := by
    apply min_eq_left
    have ht : x ^ 2 + (s * (x - a)) ^ 2 ≤ r ^ 2 := by
      rcases hx.2.eq_or_lt with h | h
      · simpa [h] using hkeq.le
      · exact (radial_mono ha hx.1 h).le.trans hkeq.le
    apply (sq_le_sq₀ (mul_nonneg hs.le (sub_nonneg.mpr hx.1)) (Real.sqrt_nonneg _)).1
    change _ ≤ (Real.sqrt (r ^ 2 - x ^ 2)) ^ 2
    rw [Real.sq_sqrt (by linarith [sq_nonneg (s * (x - a))])]
    linarith
  have harc (x : ℝ) (hx : x ∈ Icc k m) : f x = arc r x := by
    apply min_eq_right
    have ht : r ^ 2 ≤ x ^ 2 + (s * (x - a)) ^ 2 := by
      rcases hx.1.eq_or_lt with h | h
      · simpa [← h] using hkeq.ge
      · exact hkeq.ge.trans (radial_mono ha hak.le h).le
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hs.le (sub_nonneg.mpr
      (hak.le.trans hx.1)))).1
    change (Real.sqrt (r ^ 2 - x ^ 2)) ^ 2 ≤ _
    rw [Real.sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ (ha.trans (hak.le.trans hx.1))
      (ha.trans har.le)).2 (hx.2.trans (min_le_right b r))))]
    linarith
  have hn (x : ℝ) (hx : x ∈ Icc a m) : 0 ≤ f x :=
    le_min (mul_nonneg hs.le (sub_nonneg.mpr hx.1)) (Real.sqrt_nonneg _)
  rw [measureReal_def, hset, volume_underGraph hm.le hf hn,
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hm.le hn)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable a k) (hf.intervalIntegrable k m)]
  rw [intervalIntegral.integral_congr (by rwa [uIcc_of_le hak.le] : EqOn f _ _),
      intervalIntegral.integral_congr (by rwa [uIcc_of_le hkm.le] : EqOn f _ _)]
  rw [integral_line hak.le, integral_arc (ha.trans hak.le) hkm.le (min_le_right b r)]
  ring

end D5.S3.Quantum.Entanglement.BellDiagonalCHSH
