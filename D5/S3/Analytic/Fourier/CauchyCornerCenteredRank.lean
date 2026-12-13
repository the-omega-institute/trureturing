/- GID: D5/S3/Analytic/Fourier/CauchyCornerCenteredRank
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerCenteredRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Centered finite-rank approximation of the zero-extended Cauchy tail in trace norm. -/

import D5.S3.Analytic.Fourier.CauchyCornerTailCorrection
import Batteries.Tactic.OpenPrivate

/-! # Centered finite-rank approximation of the Cauchy tail -/

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set NullConeGravity HilbertSchmidt
open scoped ENNReal InnerProductSpace Topology

namespace D5.S3.Analytic.Fourier.CauchyCornerCenteredRank

open CauchyCornerTail (tailKernel cauchy_corner_tail_trace)
open CauchyCornerTrace (denom denom_re)
open CauchyCornerThin.Rows (multiplier_norm)
open D5.S3.Quantum.Analysis.Hankel (rankOneTrace rankOneTrace_norm)
open private separated_memLp separated_op kernel_add from
  D5.S3.Analytic.Fourier.CauchyCornerTailCorrection

local notation "vol" => (volume : Measure ℝ)
local notation "volPair" => (Measure.prod vol vol)
local notation "Line" => (Lp ℂ 2 vol)

private def center (m u : ℝ) : ℂ := (↑(u - m / 2) : ℂ)
private def pole (a m v : ℝ) : ℂ := (↑(v + m / 2) : ℂ) + Complex.I * ↑a
private def radius (a m N : ℝ) : ℝ := Real.sqrt (a ^ 2 + (N + m / 2) ^ 2)

private theorem radius_pos {a m N : ℝ} (hm : 0 < m) (hN : 0 < N) : 0 < radius a m N := by
  have hs : 0 < N + m / 2 := by positivity
  exact Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hs))

private theorem ratio_lt_one {a m N : ℝ} (hm : 0 < m) (hN : 0 < N) :
    m / (2 * radius a m N) < 1 := by
  have hr := radius_pos (a := a) hm hN
  have hs : N + m / 2 ≤ radius a m N := by
    apply le_of_sq_le_sq _ hr.le
    rw [radius, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg a]
  apply (div_lt_iff₀ (by positivity)).2
  linarith

private theorem center_bound {m u : ℝ} (hu : u ∈ Ioo 0 m) : ‖center m u‖ ≤ m / 2 := by
  rw [center, Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

private theorem pole_norm_sq (a m v : ℝ) :
    ‖pole a m v‖ ^ 2 = a ^ 2 + (v + m / 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [pole, Complex.mul_re, Complex.mul_im, pow_two, add_comm]

private theorem pole_bound {a m N v : ℝ} (hm : 0 < m) (hN : 0 < N) (hv : v ∈ Ioi N) :
    radius a m N ≤ ‖pole a m v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [radius, Real.sq_sqrt (by positivity), pole_norm_sq]
  have h : 0 ≤ N + m / 2 := by positivity
  have hv' : N + m / 2 ≤ v + m / 2 := by linarith [show N < v from hv]
  exact add_le_add_right (pow_le_pow_left₀ h hv' 2) _

private def outputRow (m : ℝ) (j : ℕ) : ℝ → ℂ :=
  (Ioo 0 m).indicator fun u => Complex.I * (-center m u) ^ j

private def inputRow (a m N : ℝ) (j : ℕ) : ℝ → ℂ :=
  (Ioi N).indicator fun v => (pole a m v)⁻¹ ^ (j + 1)

private theorem outputRow_sq (m : ℝ) (j : ℕ) :
    (fun u => ‖outputRow m j u‖ ^ 2) =
      (Ioo 0 m).indicator (fun u => (u - m / 2) ^ (2 * j)) := by
  funext u
  by_cases hu : u ∈ Ioo 0 m
  · simp only [outputRow, indicator_of_mem hu, norm_mul, Complex.norm_I, one_mul, norm_pow,
      norm_neg, center, Complex.norm_real, Real.norm_eq_abs, ← pow_mul, Nat.mul_comm j]
    rw [pow_mul, sq_abs, ← pow_mul]
  · simp [outputRow, hu]

private theorem outputRow_memLp (m : ℝ) (j : ℕ) : MemLp (outputRow m j) 2 vol := by
  have hmeas : Measurable (outputRow m j) := by
    unfold outputRow center
    exact (by fun_prop : Measurable (fun u : ℝ => Complex.I * (-↑(u - m / 2)) ^ j)).indicator
      measurableSet_Ioo
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable, outputRow_sq]
  exact (integrable_indicator_iff measurableSet_Ioo).2
    ((by fun_prop : Continuous (fun u : ℝ => (u - m / 2) ^ (2 * j))).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self)

private theorem outputRow_norm_sq {m : ℝ} (hm : 0 < m) (j : ℕ) :
    ‖(outputRow_memLp m j).toLp _‖ ^ 2 = m * (m / 2) ^ (2 * j) / (2 * j + 1 : ℕ) := by
  rw [KernelSections.lp_norm_sq_integral vol]
  calc
    _ = ∫ u in Ioo 0 m, (u - m / 2) ^ (2 * j) := by
      rw [← integral_indicator measurableSet_Ioo, ← outputRow_sq]
      apply integral_congr_ae
      filter_upwards [(outputRow_memLp m j).coeFn_toLp] with u hu
      rw [hu]
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm.le]
      change (∫ u in (0 : ℝ)..m, (fun x : ℝ => x ^ (2 * j)) (u + -(m / 2))) = _
      rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => x ^ (2 * j)), integral_pow]
      have hpow : (-(m / 2)) ^ (2 * j) = (m / 2) ^ (2 * j) := by
        rw [pow_mul, pow_mul, neg_sq]
      rw [zero_add, show m + -(m / 2) = m / 2 by ring, pow_succ, pow_succ, hpow]
      push_cast
      ring

private def primitive (a m v : ℝ) : ℝ := (Real.arctan ((v + m / 2) / a)) / a
private def density (a m v : ℝ) : ℝ := (a ^ 2 + (v + m / 2) ^ 2)⁻¹

private theorem primitive_deriv {a : ℝ} (ha : 0 < a) (m v : ℝ) :
    HasDerivAt (primitive a m) (density a m v) v := by
  have hi := ((hasDerivAt_id v).add_const (m / 2)).div_const a
  have hd := ((Real.hasDerivAt_arctan ((v + m / 2) / a)).comp v hi).div_const a
  convert hd using 1
  · rfl
  unfold density
  have h₁ : 1 + ((v + m / 2) / a) ^ 2 ≠ 0 := by positivity
  have h₂ : a ^ 2 + (v + m / 2) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg _)).ne'
  field_simp

private theorem primitive_limit {a : ℝ} (ha : 0 < a) (m : ℝ) :
    Tendsto (primitive a m) atTop (𝓝 ((Real.pi / 2) / a)) := by
  have hi : Tendsto (fun v : ℝ => (v + m / 2) / a) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (m / 2) tendsto_id).atTop_div_const ha
  exact ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hi).div_const a

private theorem density_integrable {a : ℝ} (ha : 0 < a) (m N : ℝ) :
    IntegrableOn (density a m) (Ioi N) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun v _ => primitive_deriv ha m v)
    (fun _ _ => by unfold density; positivity) (primitive_limit ha m)

private theorem density_integral {a m N : ℝ} (ha : 0 < a) (hm : 0 < m) (hN : 0 < N) :
    (∫ v in Ioi N, density a m v) = Real.arctan (a / (N + m / 2)) / a := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun v _ => primitive_deriv ha m v)
    (density_integrable ha m N) (primitive_limit ha m), primitive, ← sub_div,
    ← Real.arctan_inv_of_pos (by positivity : 0 < (N + m / 2) / a), inv_div]

private theorem inversePole_bound {a m N : ℝ} (hm : 0 < m) (hN : 0 < N)
    {v : ℝ} (hv : v ∈ Ioi N) : ‖(pole a m v)⁻¹‖ ≤ (radius a m N)⁻¹ := by
  rw [norm_inv, ← one_div, ← one_div]
  exact one_div_le_one_div_of_le (radius_pos hm hN) (pole_bound hm hN hv)

private theorem inputRow_energy_bound {a m N : ℝ} (hm : 0 < m) (hN : 0 < N)
    (j : ℕ) (v : ℝ) :
    ‖inputRow a m N j v‖ ^ 2 ≤
      (Ioi N).indicator (fun v => (radius a m N)⁻¹ ^ (2 * j) * density a m v) v := by
  by_cases hv : v ∈ Ioi N
  · simp only [inputRow, indicator_of_mem hv]
    calc
      _ = ‖(pole a m v)⁻¹‖ ^ (2 * j) * density a m v := by
        rw [pow_succ _ j, norm_mul, mul_pow, norm_pow, ← pow_mul, Nat.mul_comm j 2]
        congr 1
        rw [norm_inv, inv_pow, pole_norm_sq, density]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (inversePole_bound hm hN hv) (2 * j))
        (by unfold density; positivity)
  · simp [inputRow, hv]

private theorem inputRow_majorant_integrable {a : ℝ} (ha : 0 < a) (m N : ℝ) (j : ℕ) :
    Integrable ((Ioi N).indicator (fun v => (radius a m N)⁻¹ ^ (2 * j) * density a m v)) vol :=
  (integrable_indicator_iff measurableSet_Ioi).2 ((density_integrable ha m N).const_mul _)

private theorem inputRow_memLp {a m N : ℝ} (ha : 0 < a) (hm : 0 < m) (hN : 0 < N)
    (j : ℕ) : MemLp (inputRow a m N j) 2 vol := by
  have hmeas : Measurable (inputRow a m N j) := by
    unfold inputRow pole
    exact (by fun_prop :
      Measurable (fun v : ℝ => ((↑(v + m / 2) + Complex.I * ↑a : ℂ)⁻¹) ^ (j + 1))).indicator
      measurableSet_Ioi
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  apply (inputRow_majorant_integrable ha m N j).mono' (hmeas.norm.pow_const _).aestronglyMeasurable
  exact .of_forall fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inputRow_energy_bound hm hN j v

private theorem inputRow_star_norm_sq {a m N : ℝ} (ha : 0 < a) (hm : 0 < m) (hN : 0 < N)
    (j : ℕ) :
    ‖(inputRow_memLp ha hm hN j).star.toLp _‖ ^ 2 ≤
      (radius a m N)⁻¹ ^ (2 * j) * (Real.arctan (a / (N + m / 2)) / a) := by
  let h := (inputRow_memLp ha hm hN j).star
  rw [KernelSections.lp_norm_sq_integral vol]
  calc
    _ ≤ ∫ v, (Ioi N).indicator (fun v => (radius a m N)⁻¹ ^ (2 * j) * density a m v) v := by
      apply integral_mono_ae _ (inputRow_majorant_integrable ha m N j)
      · filter_upwards [h.coeFn_toLp] with v hv
        simpa only [hv, Pi.star_apply, norm_star] using inputRow_energy_bound hm hN j v
      · exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (h.toLp _))).1
          (Lp.memLp (h.toLp _))
    _ = _ := by
      rw [integral_indicator measurableSet_Ioi, integral_const_mul, density_integral ha hm hN]


private def termKernel (a m N : ℝ) (j : ℕ) (p : ℝ × ℝ) : ℂ :=
  outputRow m j p.1 * inputRow a m N j p.2

private theorem term_memLp {a m N : ℝ} (ha : 0 < a) (hm : 0 < m) (hN : 0 < N)
    (j : ℕ) : MemLp (termKernel a m N j) 2 volPair :=
  separated_memLp (outputRow_memLp m j) (inputRow_memLp ha hm hN j)

private def term {a m N : ℝ} (ha : 0 < a) (hm : 0 < m) (hN : 0 < N)
    (j : ℕ) : TraceClass Line :=
  rankOneTrace ((outputRow_memLp m j).toLp _) ((inputRow_memLp ha hm hN j).star.toLp _)

private theorem term_op {a m N : ℝ} (ha : 0 < a) (hm : 0 < m) (hN : 0 < N) (j : ℕ) :
    integralKernelOp vol (termKernel a m N j) (term_memLp ha hm hN j) = (term ha hm hN j).1 :=
  separated_op (outputRow_memLp m j) (inputRow_memLp ha hm hN j)

private theorem term_norm {a m N : ℝ} (ha : 0 < a) (hm : 0 < m) (hN : 0 < N) (k : ℕ) :
    ‖term ha hm hN k‖ ≤
      Real.sqrt (m / a * Real.arctan (a / (N + m / 2))) *
        (m / (2 * radius a m N)) ^ k / Real.sqrt (2 * (k : ℝ) + 1) := by
  have hθ : 0 ≤ Real.arctan (a / (N + m / 2)) :=
    Real.arctan_nonneg.mpr (by positivity)
  have hr := radius_pos (a := a) hm hN
  apply le_of_sq_le_sq _ (by positivity)
  rw [term, rankOneTrace_norm, mul_pow, outputRow_norm_sq hm,
    div_pow (_ * _) (Real.sqrt (2 * (k : ℝ) + 1)), mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, Real.sq_sqrt (by positivity)]
  push_cast
  calc
    _ ≤ m * (m / 2) ^ (2 * k) / (2 * (k : ℝ) + 1) *
        ((radius a m N)⁻¹ ^ (2 * k) * (Real.arctan (a / (N + m / 2)) / a)) :=
      mul_le_mul_of_nonneg_left (inputRow_star_norm_sq ha hm hN k) (by positivity)
    _ = _ := by
      have hq : m / (2 * radius a m N) = m / 2 * (radius a m N)⁻¹ := by
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, mul_assoc]
      rw [hq, mul_pow]
      ring

private def approximation {a m N : ℝ} (ha : 0 < a) (hm : 0 < m) (hN : 0 < N)
    (k : ℕ) : TraceClass Line := ∑ j ∈ Finset.range k, term ha hm hN j

private theorem approximation_rank {a m N : ℝ} (ha : 0 < a) (hm : 0 < m) (hN : 0 < N)
    (k : ℕ) : (approximation ha hm hN k).1.toLinearMap.rank ≤ (k : Cardinal) := by
  classical
  have hcoe : (approximation ha hm hN k).1 = ∑ j ∈ Finset.range k, (term ha hm hN j).1 := by
    exact Submodule.coe_sum (p := traceClassSubmodule Line) (term ha hm hN) (Finset.range k)
  rw [hcoe, ContinuousLinearMap.toLinearMap_sum]
  refine (LinearMap.rank_finsetSum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range k, (1 : Cardinal) := by
      apply Finset.sum_le_sum
      intro j _
      let x := (outputRow_memLp m j).toLp _
      let y := (inputRow_memLp ha hm hN j).star.toLp _
      change (InnerProductSpace.rankOne ℂ x y).rank ≤ 1
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      exact (InnerProductSpace.rank_rankOne hx hy).le
    _ = _ := by simp

private theorem approximation_kernel {a m N : ℝ} (ha : 0 < a) (hm : 0 < m) (hN : 0 < N)
    (k : ℕ) :
    ∃ h : MemLp (∑ j ∈ Finset.range k, termKernel a m N j) 2 volPair,
      integralKernelOp vol _ h = (approximation ha hm hN k).1 := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    refine ⟨MemLp.zero, ?_⟩
    ext1 f
    apply Lp.ext
    filter_upwards [integralKernelOp_ae vol (0 : ℝ × ℝ → ℂ) MemLp.zero f,
      Lp.coeFn_zero (μ := vol) (p := 2) (E := ℂ)] with u hu hzero
    change _ = (0 : Line) u
    simpa [hzero] using hu
  | succ k ih =>
    obtain ⟨h, he⟩ := ih
    have hK := term_memLp ha hm hN k
    rw [Finset.sum_range_succ]
    refine ⟨h.add hK, ?_⟩
    rw [kernel_add h hK, he, term_op ha hm hN]
    have hs : approximation ha hm hN (k + 1) = approximation ha hm hN k + term ha hm hN k :=
      Finset.sum_range_succ _ _
    rw [hs]
    rfl

private theorem scalar_residual (x z : ℂ) (hz : z ≠ 0) (hden : z + x ≠ 0) (k : ℕ) :
    let R := Complex.I / (z + x) -
      ∑ j ∈ Finset.range k, Complex.I * (-x) ^ j * z⁻¹ ^ (j + 1)
    R + x * R * z⁻¹ = Complex.I * (-x) ^ k * z⁻¹ ^ (k + 1) := by
  dsimp only
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
    rw [Nat.zero_add, pow_one]
    field_simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← sub_sub, mul_sub, sub_mul,
      show k + 1 + 1 = (k + 1) + 1 by rfl, pow_succ (-x) k, pow_succ z⁻¹ (k + 1)]
    linear_combination ih

private theorem cauchy_factor {a m u v : ℝ} (ha : 0 < a) :
    pole a m v + center m u ≠ 0 ∧
      (denom a u v)⁻¹ = Complex.I / (pole a m v + center m u) := by
  have hdenom : denom a u v = -Complex.I * (pole a m v + center m u) := by
    unfold denom pole center
    push_cast
    linear_combination (a : ℂ) * Complex.I_sq
  constructor
  · intro he
    have hr := denom_re a u v
    rw [hdenom, he, mul_zero, Complex.zero_re] at hr
    exact ha.ne' hr.symm
  · rw [hdenom, mul_inv, div_eq_mul_inv]
    congr 1
    apply inv_eq_of_mul_eq_one_left
    linear_combination -Complex.I_sq

set_option maxHeartbeats 1000000 in
-- Operator congruence elaborates dependent square-integrability witnesses.
private theorem approximation_error {a m N : ℝ} (ha : 0 < a) (hm : 0 < m) (hN : 0 < N)
    (k : ℕ) (hK : MemLp (tailKernel a m (Ioi N)) 2 volPair)
    (hT : IsTraceClass (integralKernelOp vol (tailKernel a m (Ioi N)) hK)) :
    ‖TraceClass.ofOperator _ hT - approximation ha hm hN k‖ ≤
      Real.sqrt (m / a * Real.arctan (a / (N + m / 2))) *
        (m / (2 * radius a m N)) ^ k /
        (Real.sqrt (2 * (k : ℝ) + 1) * (1 - m / (2 * radius a m N))) := by
  let K := tailKernel a m (Ioi N)
  let L := ∑ j ∈ Finset.range k, termKernel a m N j
  let R := K - L
  obtain ⟨hL, hLO⟩ := approximation_kernel ha hm hN k
  have hR : MemLp R 2 volPair := hK.sub hL
  let D := TraceClass.ofOperator _ hT - approximation ha hm hN k
  have hD : D.1 = integralKernelOp vol R hR := by
    have hsum : K =ᵐ[volPair] R + L := .of_forall fun xy => by
      change K xy = K xy - L xy + L xy
      ring
    change integralKernelOp vol K hK - _ = _
    rw [integralKernelOp_congr_ae vol _ (hR.add hL) hsum, kernel_add hR hL, hLO,
      add_sub_cancel_right]
  let x := (Ioo 0 m).indicator (center m)
  let b := (Ioi N).indicator fun v => (pole a m v)⁻¹
  have hxb (u : ℝ) : ‖x u‖ ≤ m / 2 := by
    by_cases hu : u ∈ Ioo 0 m
    · simpa [x, hu] using center_bound hu
    · simpa [x, hu] using (show 0 ≤ m / 2 by positivity)
  have hbb (v : ℝ) : ‖b v‖ ≤ (radius a m N)⁻¹ := by
    by_cases hv : v ∈ Ioi N
    · simpa [b, hv] using inversePole_bound (a := a) hm hN hv
    · simp [b, hv, (radius_pos (a := a) hm hN).le]
  have hxm : Measurable x := by
    unfold x center
    exact (by fun_prop : Measurable (fun u : ℝ => (↑(u - m / 2) : ℂ))).indicator
      measurableSet_Ioo
  have hbm : Measurable b := by
    unfold b pole
    exact (by fun_prop : Measurable (fun v : ℝ => (↑(v + m / 2) + Complex.I * ↑a : ℂ)⁻¹)).indicator
      measurableSet_Ioi
  have hx : MemLp x ∞ vol :=
    memLp_top_of_bound hxm.aestronglyMeasurable _ (.of_forall hxb)
  have hb : MemLp b ∞ vol :=
    memLp_top_of_bound hbm.aestronglyMeasurable _ (.of_forall hbb)
  let A := mulOp vol x hx
  let B := mulOp vol b hb
  have hA : ‖A‖ ≤ m / 2 := multiplier_norm (by positivity) hx hxb
  have hB : ‖B‖ ≤ (radius a m N)⁻¹ :=
    multiplier_norm (inv_nonneg.mpr (radius_pos hm hN).le) hb hbb
  let WR := fun xy : ℝ × ℝ => x xy.1 * R xy * b xy.2
  obtain ⟨hWR, hARB⟩ : ∃ h : MemLp WR 2 volPair,
      A * integralKernelOp vol R hR * B = integralKernelOp vol WR h :=
    ⟨_, integralKernelOp_mulOp_both vol R hR x b hx hb⟩
  have hresolve : R + WR =ᵐ[volPair] termKernel a m N k := by
    refine .of_forall fun ⟨u, v⟩ => ?_
    by_cases hu : u ∈ Ioo 0 m <;> by_cases hv : v ∈ Ioi N
    · have huv : (u, v) ∈ Ioo 0 m ×ˢ Ioi N := ⟨hu, hv⟩
      have hz : pole a m v ≠ 0 := norm_pos_iff.mp
        ((radius_pos (a := a) hm hN).trans_le (pole_bound hm hN hv))
      obtain ⟨hden, he⟩ := cauchy_factor (m := m) (u := u) (v := v) ha
      simp only [Pi.add_apply, Pi.sub_apply, R, WR, K, L, x, b, tailKernel, termKernel,
        outputRow, inputRow, Finset.sum_apply, indicator_of_mem huv, indicator_of_mem hu,
        indicator_of_mem hv, he]
      exact scalar_residual _ _ hz hden k
    all_goals
      have huv : (u, v) ∉ Ioo 0 m ×ˢ Ioi N := by rw [mem_prod]; tauto
      simp [R, WR, K, L, x, b, tailKernel, termKernel, outputRow, inputRow, huv, hu, hv,
        Finset.sum_apply]
  let E := TraceClass.ofOperator (A * D.1 * B)
    (isTraceClass_mul_mul (TraceClass.isTraceClass_coe D))
  have hDE : D + E = term ha hm hN k := by
    apply Subtype.ext
    change D.1 + A * D.1 * B = _
    rw [hD, hARB, ← kernel_add hR hWR,
      integralKernelOp_congr_ae vol _ (term_memLp ha hm hN k) hresolve, term_op]
  let q := m / (2 * radius a m N)
  have hq : q < 1 := ratio_lt_one hm hN
  have hE : ‖E‖ ≤ q * ‖D‖ := by
    rw [TraceClass.norm_eq_traceNorm E]
    calc
      _ ≤ ‖A‖ * ‖D‖ * ‖B‖ := by
        rw [TraceClass.norm_eq_traceNorm D]
        exact traceNorm_mul_mul_le (TraceClass.isTraceClass_coe D) _
      _ ≤ (m / 2) * ‖D‖ * (radius a m N)⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) hB (norm_nonneg _)
          (by positivity)
      _ = _ := by unfold q; ring
  have htriangle : ‖D‖ ≤ ‖term ha hm hN k‖ + ‖E‖ := by
    rw [eq_sub_of_add_eq hDE]
    exact norm_sub_le _ _
  have hbound : ‖D‖ ≤ Real.sqrt (m / a * Real.arctan (a / (N + m / 2))) * q ^ k /
      Real.sqrt (2 * (k : ℝ) + 1) / (1 - q) := by
    apply (le_div_iff₀ (sub_pos.mpr hq)).2
    linarith only [htriangle, hE, term_norm ha hm hN k]
  rwa [div_div] at hbound

/-- The positive-regularization Cauchy tail admits a rank-at-most-`k` approximation in the
full trace norm. The rank is the cardinal dimension of the range on complex Lebesgue L². -/
theorem cauchy_corner_centered_rank_approximation (a m N : ℝ) (ha : 0 < a) (hm : 0 < m)
    (hN : 0 < N) (k : ℕ) :
    let S := N + m / 2
    let q := m / (2 * Real.sqrt (a ^ 2 + S ^ 2))
    let θ := Real.arctan (a / S)
    q < 1 ∧
      ∃ (hK : MemLp (tailKernel a m (Ioi N)) 2 volPair)
        (hT : IsTraceClass (integralKernelOp vol (tailKernel a m (Ioi N)) hK))
        (Q : TraceClass Line),
        Q.1.toLinearMap.rank ≤ (k : Cardinal) ∧
          ‖TraceClass.ofOperator _ hT - Q‖ ≤
            Real.sqrt (m / a * θ) * q ^ k /
              (Real.sqrt (2 * (k : ℝ) + 1) * (1 - q)) := by
  dsimp only
  obtain ⟨hK, hT, _⟩ := cauchy_corner_tail_trace a m N (Ioi N) ha hm.le hN.le
    measurableSet_Ioi Subset.rfl
  exact ⟨ratio_lt_one hm hN, hK, hT, approximation ha hm hN k,
    approximation_rank ha hm hN k, approximation_error ha hm hN k hK hT⟩

end D5.S3.Analytic.Fourier.CauchyCornerCenteredRank
