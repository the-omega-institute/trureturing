/- GID: D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffPowerRemainder
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffPowerRemainder
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Determine the leading remainder at the quadratic removal cutoff for one-sided power densities. -/

import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffSmoothness
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open CostTransport.JointCappedZeroMoments Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false

namespace CostTransport.CutoffEnvelope

private theorem tendsto_length_div_mass_rpow {ι : Type*} {l : Filter ι}
    {length mass : ι → ℝ} {p A : ℝ}
    (pPos : 0 < p) (aPos : 0 < A)
    (lengthPos : ∀ᶠ i in l, 0 < length i)
    (massPos : ∀ᶠ i in l, 0 < mass i)
    (massRate : Tendsto (fun i => mass i / length i ^ p) l (𝓝 A)) :
    Tendsto (fun i => length i / mass i ^ p⁻¹) l (𝓝 (A ^ (-p⁻¹))) := by
  apply (massRate.rpow_const (Or.inl aPos.ne')).congr'
  filter_upwards [lengthPos, massPos] with i hi hm
  rw [Real.div_rpow hm.le (Real.rpow_nonneg hi.le _), Real.rpow_neg hm.le,
    ← Real.rpow_mul hi.le, mul_neg, mul_inv_cancel₀ pPos.ne',
    Real.rpow_neg hi.le, Real.rpow_one, div_inv_eq_mul]
  ring

private theorem tendsto_length_div_max_mass_rpow {ι : Type*} {l : Filter ι}
    {length mass : ι → ℝ} {p P A : ℝ}
    (pPos : 0 < p) (pLe : p ≤ P) (aPos : 0 < A)
    (lengthPos : ∀ᶠ i in l, 0 < length i)
    (massPos : ∀ᶠ i in l, 0 < mass i)
    (massZero : Tendsto mass l (𝓝 0))
    (massRate : Tendsto (fun i => mass i / length i ^ p) l (𝓝 A)) :
    Tendsto (fun i => length i / mass i ^ P⁻¹) l
      (𝓝 (if p = P then A ^ (-p⁻¹) else 0)) := by
  have limit := tendsto_length_div_mass_rpow pPos aPos lengthPos massPos massRate
  by_cases same : p = P
  · simpa [same] using limit
  · have ePos : 0 < p⁻¹ - P⁻¹ := by
      apply sub_pos.mpr
      exact (inv_lt_inv₀ (pPos.trans_le pLe) pPos).mpr (lt_of_le_of_ne pLe same)
    rw [ite_eq_right same, ← mul_zero (A ^ (-p⁻¹))]
    apply (limit.mul (massZero.rpow_const_nhds_zero ePos)).congr'
    filter_upwards [massPos] with i hm
    rw [sub_eq_add_neg, Real.rpow_add hm, Real.rpow_neg hm.le]
    field_simp [Real.rpow_pos_of_pos hm]

private theorem tendsto_shared_mass_div_sum_rpow {ι : Type*} {l : Filter ι}
    {left right mass : ι → ℝ} {p q A D : ℝ}
    (pPos : 0 < p) (qPos : 0 < q) (aPos : 0 < A) (dPos : 0 < D)
    (leftPos : ∀ᶠ i in l, 0 < left i) (rightPos : ∀ᶠ i in l, 0 < right i)
    (massPos : ∀ᶠ i in l, 0 < mass i) (massZero : Tendsto mass l (𝓝 0))
    (leftRate : Tendsto (fun i => mass i / left i ^ p) l (𝓝 A))
    (rightRate : Tendsto (fun i => mass i / right i ^ q) l (𝓝 D)) :
    let P := max p q
    let c := (if p = P then A ^ (-p⁻¹) else 0) + (if q = P then D ^ (-q⁻¹) else 0)
    Tendsto (fun i => mass i / (left i + right i) ^ P) l (𝓝 (c ^ (-P))) := by
  let P := max p q
  let c := (if p = P then A ^ (-p⁻¹) else 0) + (if q = P then D ^ (-q⁻¹) else 0)
  change Tendsto (fun i => mass i / (left i + right i) ^ P) l (𝓝 (c ^ (-P)))
  have PPos : 0 < P := pPos.trans_le (le_max_left _ _)
  have cPos : 0 < c := by
    rcases le_total p q with hpq | hqp
    · simp only [c, P, max_eq_right hpq]
      exact add_pos_of_nonneg_of_pos (by split_ifs <;> positivity) (Real.rpow_pos_of_pos dPos _)
    · simp only [c, P, max_eq_left hqp]
      exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos aPos _) (by split_ifs <;> positivity)
  have leftLimit := tendsto_length_div_max_mass_rpow pPos (le_max_left p q) aPos
    leftPos massPos massZero leftRate
  have rightLimit := tendsto_length_div_max_mass_rpow qPos (le_max_right p q) dPos
    rightPos massPos massZero rightRate
  have sumLimit : Tendsto (fun i => (left i + right i) / mass i ^ P⁻¹) l (𝓝 c) := by
    simpa only [P, c, add_div] using leftLimit.add rightLimit
  apply (sumLimit.rpow_const (Or.inl cPos.ne')).congr'
  filter_upwards [leftPos, rightPos, massPos] with i hl hr hm
  rw [Real.div_rpow (add_nonneg hl.le hr.le) (Real.rpow_nonneg hm.le _),
    Real.rpow_neg (add_nonneg hl.le hr.le),
    ← Real.rpow_mul hm.le, mul_neg, inv_mul_cancel₀ PPos.ne',
    Real.rpow_neg hm.le, Real.rpow_one, div_inv_eq_mul]
  ring

private theorem primitive_positive_near_zero {F : ℝ → ℝ} {p A : ℝ} (hA : 0 < A)
    (hBound : Tendsto (fun t => F t / t ^ p) (𝓝[>] (0 : ℝ)) (𝓝 A)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < F t := by
  have h := (tendsto_order.mp hBound).1 0 hA
  filter_upwards [h, eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht hp
  exact (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hp _)).mp ht

private theorem tendsto_positive_part_of_sum {part : ℝ → ℝ}
    (positive : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < part t)
    (bounded : ∀ᶠ t in 𝓝[>] (0 : ℝ), part t ≤ t) :
    Tendsto part (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨squeeze_zero' (positive.mono fun _ h => h.le) bounded
    (tendsto_id.mono_left nhdsWithin_le_nhds), positive⟩

private theorem integral_offset_bounds {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b) (hn : ∀ x ∈ Icc a b, 0 ≤ f x) :
    0 ≤ (∫ x in a..b, (x - a) * f x) ∧
      (∫ x in a..b, (x - a) * f x) ≤ (b - a) * (∫ x in a..b, f x) := by
  have hc : Continuous (fun x => (x - a) * f x) :=
    (continuous_id.sub continuous_const).mul hf
  constructor
  · exact intervalIntegral.integral_nonneg hab (fun x hx => mul_nonneg (sub_nonneg.mpr hx.1) (hn x hx))
  · rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab (hc.intervalIntegrable _ _)
      ((continuous_const.mul hf).intervalIntegrable a b) (fun x hx =>
        mul_le_mul_of_nonneg_right (sub_le_sub_right hx.2 a) (hn x hx))

private theorem tendsto_paired_moment_div_rpow {f : ℝ → ℝ} (hf : Continuous f)
    {a b p A : ℝ} {left right mass : ℝ → ℝ}
    (hpair : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ left t ∧ left t ≤ t ∧
      0 ≤ right t ∧ right t ≤ t ∧ 0 ≤ mass t ∧
      (∫ x in a..(a + left t), f x) = mass t ∧
      (∫ x in b..(b + right t), f x) = mass t ∧
      (∀ x ∈ Icc a (a + left t), 0 ≤ f x) ∧
      (∀ x ∈ Icc b (b + right t), 0 ≤ f x))
    (hrate : Tendsto (fun t => mass t / t ^ p) (𝓝[>] (0 : ℝ)) (𝓝 A)) :
    Tendsto (fun t => ((∫ x in b..(b + right t), x * f x) -
      (∫ x in a..(a + left t), x * f x)) / t ^ p) (𝓝[>] (0 : ℝ)) (𝓝 ((b - a) * A)) := by
  have htends : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlower : Tendsto (fun t => (b - a - t) * (mass t / t ^ p))
      (𝓝[>] (0 : ℝ)) (𝓝 ((b - a) * A)) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub htends).mul hrate
  have hupper : Tendsto (fun t => (b - a + t) * (mass t / t ^ p))
      (𝓝[>] (0 : ℝ)) (𝓝 ((b - a) * A)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add htends).mul hrate
  have moment_split (u v : ℝ) :
      (∫ x in u..v, (x - u) * f x) =
        (∫ x in u..v, x * f x) - u * (∫ x in u..v, f x) := by
    simp only [sub_mul]
    have hxf : IntervalIntegrable (fun x => x * f x) volume u v :=
      (continuous_id.mul hf).intervalIntegrable _ _
    have huf : IntervalIntegrable (fun x => u * f x) volume u v :=
      (continuous_const.mul hf).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hxf huf, intervalIntegral.integral_const_mul]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  all_goals
    filter_upwards [hpair, self_mem_nhdsWithin] with t ⟨hl, hlt, hr, hrt, hm, hma, hmb, hna, hnb⟩
      (ht : 0 < t)
    obtain ⟨hal, hau⟩ := integral_offset_bounds hf (le_add_of_nonneg_right hl) hna
    obtain ⟨hbl, hbu⟩ := integral_offset_bounds hf (le_add_of_nonneg_right hr) hnb
    rw [moment_split, hma] at hal hau
    rw [moment_split, hmb] at hbl hbu
    rw [add_sub_cancel_left] at hau hbu
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg ht.le _)
  · nlinarith [mul_le_mul_of_nonneg_right hlt hm]
  · nlinarith [mul_le_mul_of_nonneg_right hrt hm]

private theorem tendsto_remainder_div_rpow {g dg : ℝ → ℝ} {p D : ℝ}
    (hp : 0 ≤ p) (h0 : ContinuousAt g 0) (hzero : g 0 = 0)
    (hg : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt g (dg t) t)
    (hrate : Tendsto (fun t => dg t / t ^ p) (𝓝[>] (0 : ℝ)) (𝓝 D)) :
    Tendsto (fun t => g t / t ^ (p + 1)) (𝓝[>] (0 : ℝ)) (𝓝 (D / (p + 1))) := by
  have hp1 : 0 < p + 1 := by linarith
  have hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt (fun x : ℝ => x ^ (p + 1))
      ((p + 1) * t ^ p) t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simpa only [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl ht.ne')
  have hdne : ∀ᶠ t in 𝓝[>] (0 : ℝ), (p + 1) * t ^ p ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (mul_pos hp1 (Real.rpow_pos_of_pos ht _)).ne'
  have hg0 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) := h0.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hzero] at h
  have hp0 : Tendsto (fun t : ℝ => t ^ (p + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hp1
  apply HasDerivAt.lhopital_zero_nhdsGT hg hd hdne hg0 hp0
  convert hrate.div_const (p + 1) using 1
  ext t
  rw [div_div, mul_comm]

private theorem primitivePowerRate {f : ℝ → ℝ} (hf : Continuous f)
    {a p A : ℝ} (hp : 1 ≤ p)
    (h : Tendsto (fun t : ℝ => f (a + t) / t ^ (p - 1)) (𝓝[>] (0 : ℝ)) (𝓝 A)) :
    Tendsto (fun t : ℝ => (∫ x in a..(a + t), f x) / t ^ p)
      (𝓝[>] (0 : ℝ)) (𝓝 (A / p)) := by
  let G : ℝ → ℝ := fun t => ∫ x in a..(a + t), f x
  have hG (t : ℝ) : HasDerivAt G (f (a + t)) t := by
    have outer := (hf.integral_hasStrictDerivAt a (a + t)).hasDerivAt
    have inner : HasDerivAt (fun t : ℝ => a + t) 1 t :=
      (hasDerivAt_id t).const_add a
    have hd := outer.comp t inner
    rw [mul_one] at hd
    exact hd
  have tG := tendsto_remainder_div_rpow (show 0 ≤ p - 1 by linarith)
    (hG 0).continuousAt (by simp [G]) (Eventually.of_forall hG) h
  simpa only [sub_add_cancel, G] using tG

private theorem rateOfQualifiedCutoffs {F G left right : ℝ → ℝ}
    {p q A D : ℝ} (Fc : Continuous F) (F0 : F 0 = 0) (G0 : G 0 = 0)
    (pPos : 0 < p) (qPos : 0 < q) (aPos : 0 < A) (dPos : 0 < D)
    (leftRate : Tendsto (fun t => F t / t ^ p) (𝓝[>] (0 : ℝ)) (𝓝 A))
    (rightRate : Tendsto (fun t => G t / t ^ q) (𝓝[>] (0 : ℝ)) (𝓝 D))
    (hpair : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ left t ∧ 0 ≤ right t ∧
      left t + right t = t ∧ F (left t) = G (right t)) :
    let P := max p q
    let c := (if p = P then A ^ (-p⁻¹) else 0) + (if q = P then D ^ (-q⁻¹) else 0)
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < F (left t)) ∧
      Tendsto (fun t => F (left t) / t ^ P) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ (-P))) := by
  have Fpositive := primitive_positive_near_zero aPos leftRate
  have Gpositive := primitive_positive_near_zero dPos rightRate
  have hstrict : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < left t ∧ 0 < right t := by
    filter_upwards [hpair, Fpositive, Gpositive] with t ⟨hl, hr, hs, hm⟩ hFt hGt
    constructor
    · refine lt_of_le_of_ne hl ?_
      intro he
      have he' : right t = t := by simpa [← he] using hs
      rw [← he, he', F0] at hm
      exact hGt.ne' hm.symm
    · refine lt_of_le_of_ne hr ?_
      intro he
      have he' : left t = t := by simpa [← he] using hs
      rw [← he, he', G0] at hm
      exact hFt.ne' hm
  have hLeft := tendsto_positive_part_of_sum (hstrict.mono fun _ h => h.1)
    (hpair.mono fun _ h => by linarith [h.2.1, h.2.2.1])
  have hRight := tendsto_positive_part_of_sum (hstrict.mono fun _ h => h.2)
    (hpair.mono fun _ h => by linarith [h.1, h.2.2.1])
  have hmPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < F (left t) := hLeft Fpositive
  have massZero : Tendsto (F ∘ left) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hF0 : Tendsto F (𝓝 (0 : ℝ)) (𝓝 (F 0)) := Fc.continuousAt
    have hcomp : Tendsto (F ∘ left) (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) :=
      hF0.comp (hLeft.mono_right nhdsWithin_le_nhds)
    rwa [F0] at hcomp
  have hRatioRight : Tendsto (fun t => F (left t) / right t ^ q) (𝓝[>] (0 : ℝ)) (𝓝 D) := by
    apply (rightRate.comp hRight).congr'
    filter_upwards [hpair] with t ht
    simp only [Function.comp_apply, ht.2.2.2]
  refine ⟨hmPos, ?_⟩
  have hh := tendsto_shared_mass_div_sum_rpow pPos qPos aPos dPos
    (hstrict.mono fun _ h => h.1) (hstrict.mono fun _ h => h.2)
    hmPos massZero (leftRate.comp hLeft) hRatioRight
  apply hh.congr'
  filter_upwards [hpair] with t ht
  rw [ht.2.2.1]

private theorem quadratic_cutoff_boundary_power_remainder_global {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ t, 0 ≤ f t) {r pL pR cL cR : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1)
    (hpL : 1 ≤ pL) (hpR : 1 ≤ pR) (hcL : 0 < cL) (hcR : 0 < cR)
    (leftRate : Tendsto (fun t : ℝ => f (-1 + t) / t ^ (pL - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 cL))
    (rightRate : Tendsto (fun t : ℝ => f (r + t) / t ^ (pR - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 cR)) :
    let B := ∫ x in r..(1 : ℝ), f x
    let b := 1 - r
    let H := envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) (densityCap hf) B
    let M := ∫ x in r..(1 : ℝ), x * f x
    let Q := fun z : ℝ => H b + M * (z - b) + B / 4 * (z ^ 2 - b ^ 2)
    let p := max pL pR
    let s := (if pL = p then (cL / pL) ^ (-pL⁻¹) else 0) +
      (if pR = p then (cR / pR) ^ (-pR⁻¹) else 0)
    (∀ z ∈ Ico b 2, H z = Q z) ∧
      Tendsto (fun t : ℝ => (H (b - t) - Q (b - t)) / t ^ (p + 1))
        (𝓝[>] (0 : ℝ)) (𝓝 ((r + 1) * s ^ (-p) / (p + 1))) := by
  let B := ∫ x in r..(1 : ℝ), f x
  let b := 1 - r
  let c := -1 + r
  let H := envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) (densityCap hf) B
  let M := ∫ x in r..(1 : ℝ), x * f x
  let Q := fun z : ℝ => H b + M * (z - b) + B / 4 * (z ^ 2 - b ^ 2)
  let p := max pL pR
  let s := (if pL = p then (cL / pL) ^ (-pL⁻¹) else 0) +
    (if pR = p then (cR / pR) ^ (-pR⁻¹) else 0)
  have hb : b ∈ Ioo (-2 : ℝ) 2 := ⟨by dsimp [b]; linarith [hr.2], by dsimp [b]; linarith [hr.1]⟩
  have hc : c ∈ Ioo (-2 : ℝ) 2 := ⟨by dsimp [c]; linarith [hr.1], by dsimp [c]; linarith [hr.2]⟩
  have hnK : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x := fun x _ => hn x
  have hQ (z : ℝ) : HasDerivAt Q (M + B * z / 2) z := by
    have hi := hasDerivAt_id z
    have h := (((hi.sub_const b).const_mul M).const_add (H b)).add
      (((hi.pow 2).sub_const (b ^ 2)).const_mul (B / 4))
    convert h using 1
    · rfl
    · norm_num [id]; ring
  have hfixed (z : ℝ) (hz : z ∈ Ico b 2) : HasDerivAt H (M + B * z / 2) z := by
    have hL : -z - r ≤ -1 := by have := hz.1; dsimp [b] at this; linarith
    have hZ : z ∈ Ioo (-2 : ℝ) 2 := ⟨hb.1.trans_le hz.1, hz.2⟩
    have hLR : -z - r < r := hL.trans_lt hr.1
    have d := derivativeAtClippedTails hf hnK hr hLR hZ (by ring)
      (B := B) (by simp [max_eq_left hL, B])
    simpa only [max_eq_left hL, intervalIntegral.integral_same, zero_add, M] using d
  have hQb : Q b = H b := by simp [Q]
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain h | h := eq_or_lt_of_le hz.1
    · exact h ▸ hQb.symm
    have hdiff (x : ℝ) (hx : x ∈ Icc b z) : HasDerivAt (fun y => H y - Q y) 0 x := by
      have hd := (hfixed x ⟨hx.1, hx.2.trans_lt hz.2⟩).sub (hQ x)
      rw [sub_self] at hd
      exact hd
    have hcont : ContinuousOn (fun y => H y - Q y) (Icc b z) := fun x hx =>
      (hdiff x hx).continuousAt.continuousWithinAt
    obtain ⟨x, hx, heq⟩ := exists_hasDerivAt_eq_slope (fun y => H y - Q y)
      (fun _ => 0) h hcont (fun x hx => hdiff x (Ioo_subset_Icc_self hx))
    have hzero := (div_eq_zero_iff.mp heq.symm).resolve_right (sub_ne_zero.mpr h.ne')
    rw [hQb, sub_self, sub_zero] at hzero
    exact sub_eq_zero.mp hzero
  obtain ⟨l₀, r₀, _, _, _, _, hsteps, hqual⟩ :=
    pairedClippedTailsNear hf hn hr hr.1 hc rfl (B := B) (by simp [B])
  let left := fun t : ℝ => l₀ (c + t) - (-1)
  let right := fun t : ℝ => r₀ (c + t) - r
  let F := fun t : ℝ => ∫ x in (-1 : ℝ)..(-1 + t), f x
  let G := fun t : ℝ => ∫ x in r..(r + t), f x
  have near : Tendsto (fun t : ℝ => c + t) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    have ht : Tendsto (fun t : ℝ => c + t) (𝓝 0) (𝓝 (c + 0)) :=
      (continuous_const.add continuous_id).continuousAt
    rw [add_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hbalance : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ left t ∧ 0 ≤ right t ∧
      left t + right t = t ∧ F (left t) = G (right t) := by
    filter_upwards [near hqual, self_mem_nhdsWithin] with t ht (hp : 0 < t)
    obtain ⟨hl, hrr⟩ := hsteps (c + t)
    rw [add_sub_cancel_left, min_eq_left hp.le, max_eq_right hp.le] at hl hrr
    refine ⟨hl.1, hrr.1, ?_, ?_⟩
    · dsimp [left, right, c] at *
      linarith [ht.2.2.2.1]
    · have hl₀ : (-1 : ℝ) ≤ l₀ (c + t) := by linarith [hl.1]
      have ha : -1 + left t = l₀ (c + t) := by dsimp [left]; ring
      have hd : r + right t = r₀ (c + t) := by dsimp [right]; ring
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := volume) r (r₀ (c + t)))
        (hf.intervalIntegrable (r₀ (c + t)) 1)
      have hm := ht.2.2.2.2
      rw [max_eq_right hl₀] at hm
      dsimp [F, G, B] at *
      rw [ha, hd]
      linarith
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t => by
    apply ContinuousAt.comp (g := fun y => ∫ x in (-1 : ℝ)..y, f x)
    · exact (hf.integral_hasStrictDerivAt (-1) (-1 + t)).hasDerivAt.continuousAt
    · fun_prop
  have pLp : 0 < pL := by linarith
  have pRp : 0 < pR := by linarith
  have ⟨massPos, massRate⟩ := rateOfQualifiedCutoffs hF
    (show F 0 = 0 by simp [F]) (show G 0 = 0 by simp [G]) pLp pRp
    (div_pos hcL pLp) (div_pos hcR pRp)
    (primitivePowerRate hf hpL leftRate) (primitivePowerRate hf hpR rightRate) hbalance
  let dg := fun t : ℝ => (∫ x in r..(r + right t), x * f x) -
    (∫ x in (-1 : ℝ)..(-1 + left t), x * f x)
  let g := fun t : ℝ => H (b - t) - Q (b - t)
  have momentRate : Tendsto (fun t => dg t / t ^ p) (𝓝[>] (0 : ℝ))
      (𝓝 ((r + 1) * s ^ (-p))) := by
    apply (show r - (-1 : ℝ) = r + 1 by ring) ▸ tendsto_paired_moment_div_rpow hf ?_ massRate
    filter_upwards [hbalance, massPos] with t ⟨hl, hrr, hs, hm⟩ hpos
    exact ⟨hl, by linarith, hrr, by linarith, hpos.le, rfl, hm.symm,
      fun x _ => hn x, fun x _ => hn x⟩
  have dgAt : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt g (dg t) t := by
    filter_upwards [near hqual, hbalance] with t ⟨hR, hLR, hsum, hcenter, hm⟩ hbal
    have hleft : (-1 : ℝ) ≤ l₀ (c + t) := by have := hbal.1; dsimp [left] at this; linarith
    have hh : c + t = -(b - t) := by dsimp [b, c]; ring
    dsimp only at hR hLR hsum hcenter hm
    rw [hh] at hsum
    have hcenter' := hcenter.trans hh
    have hz : b - t ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hsum.2], by linarith [hsum.1]⟩
    have hd := derivativeAtClippedTails hf hnK hR hLR hz hcenter' hm
    have inner : HasDerivAt (fun t => b - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub b
    have hdiff := (hd.sub (hQ (b - t))).comp t inner
    have ha : -1 + left t = l₀ (c + t) := by dsimp [left]; ring
    have hR' : r + right t = r₀ (c + t) := by dsimp [right]; ring
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((continuous_id.mul hf).intervalIntegrable (μ := volume) r (r₀ (c + t)))
      ((continuous_id.mul hf).intervalIntegrable (r₀ (c + t)) 1)
    have hcoeff :
        (((∫ x in (-1 : ℝ)..max (-1) (l₀ (c + t)), x * f x) +
          (∫ x in r₀ (c + t)..(1 : ℝ), x * f x) + B * (b - t) / 2) -
            (M + B * (b - t) / 2)) * (-1) = dg t := by
      dsimp [dg, M]
      rw [ha, hR', max_eq_right hleft]
      simp only [Pi.mul_apply, id_eq] at hadd
      linarith only [hadd]
    rw [hcoeff] at hdiff
    exact hdiff
  have g0 : g 0 = 0 := by simp [g, hQb]
  have gCont : ContinuousAt g 0 := by
    have cont : ContinuousAt (H - Q) (b - 0) := by
      rw [sub_zero]
      exact (hfixed b ⟨le_rfl, hb.2⟩).continuousAt.sub (hQ b).continuousAt
    have inner : ContinuousAt (fun t : ℝ => b - t) 0 :=
      (continuous_const.sub continuous_id).continuousAt
    exact cont.comp inner
  exact tendsto_remainder_div_rpow (pLp.le.trans (le_max_left pL pR))
    gCont g0 dgAt momentRate

/-- The leading correction to the fixed-upper-tail quadratic continuation,
when the two incoming densities have one-sided power asymptotics. -/
theorem quadratic_cutoff_boundary_power_remainder {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x) {C : FiniteMeasure ℝ}
    (hC : (C : Measure ℝ) = (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (f x)))
    {r B pL pR cL cR : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1)
    (hB : (C : Measure ℝ).real (Ioc r 1) = B)
    (hpL : 1 ≤ pL) (hpR : 1 ≤ pR) (hcL : 0 < cL) (hcR : 0 < cR)
    (leftRate : Tendsto (fun t : ℝ => f (-1 + t) / t ^ (pL - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 cL))
    (rightRate : Tendsto (fun t : ℝ => f (r + t) / t ^ (pR - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 cR)) :
    let b := 1 - r
    let H := envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) C B
    let M := ∫ x in Ioc r 1, x ∂(C : Measure ℝ)
    let Q := fun z : ℝ => H b + M * (z - b) + B / 4 * (z ^ 2 - b ^ 2)
    let p := max pL pR
    let s := (if pL = p then (cL / pL) ^ (-pL⁻¹) else 0) +
      (if pR = p then (cR / pR) ^ (-pR⁻¹) else 0)
    (∀ z ∈ Ico b 2, H z = Q z) ∧
      Tendsto (fun t : ℝ => (H (b - t) - Q (b - t)) / t ^ (p + 1))
        (𝓝[>] (0 : ℝ)) (𝓝 ((r + 1) * s ^ (-p) / (p + 1))) := by
  subst B
  let project : ℝ → Icc (-1 : ℝ) 1 := projIcc (-1) 1 (by norm_num)
  let g : ℝ → ℝ := fun x => f (project x)
  have hg : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp hf).comp continuous_projIcc
  have hgn (x : ℝ) : 0 ≤ g x := hn (project x) (project x).property
  have heq (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : g x = f x := by
    simp [g, project, projIcc_of_mem _ hx]
  have hcap : C = densityCap hg := by
    apply FiniteMeasure.toMeasure_injective
    rw [hC]
    change (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (f x)) =
      (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (g x))
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    simp [heq x hx]
  have shiftRate {a q A : ℝ} (ha : a ∈ Ico (-1 : ℝ) 1)
      (rate : Tendsto (fun t : ℝ => f (a + t) / t ^ q) (𝓝[>] (0 : ℝ)) (𝓝 A)) :
      Tendsto (fun t : ℝ => g (a + t) / t ^ q) (𝓝[>] (0 : ℝ)) (𝓝 A) := by
    apply rate.congr'
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ha.2)] with t ht
    rw [heq _ ⟨by linarith [ha.1, ht.1], by linarith [ht.2]⟩]
  have hleft := shiftRate (a := -1) ⟨le_rfl, by norm_num⟩ leftRate
  have hright := shiftRate (a := r) ⟨hr.1.le, hr.2⟩ rightRate
  have readouts := tail_readouts hg (fun x _ => hgn x) (L := -1) (R := r) le_rfl hr.1.le hr.2.le
  simp only [Ico_self, empty_union, intervalIntegral.integral_same, zero_add] at readouts
  simp only [hcap, readouts.1, readouts.2]
  exact quadratic_cutoff_boundary_power_remainder_global hg hgn hr hpL hpR hcL hcR hleft hright

end CostTransport.CutoffEnvelope
