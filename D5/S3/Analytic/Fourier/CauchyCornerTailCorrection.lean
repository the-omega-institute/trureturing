/- GID: D5/S3/Analytic/Fourier/CauchyCornerTailCorrection
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerTailCorrection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: First relative correction for the full trace norm of a distant Cauchy tail. -/

import D5.S3.Analytic.Fourier.CauchyCornerRectangle
import D5.S3.Analytic.Fourier.CauchyCornerThinCorrection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The distant-input Cauchy corner -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Set NullConeGravity HilbertSchmidt
open InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace D5.S3.Analytic.Fourier.CauchyCornerTailCorrection

open CauchyCornerTail
open CauchyCornerThin.Rows
open CauchyCornerTrace (denom denom_re)
open D5.S3.Quantum.Analysis.Hankel (rankOneTrace rankOneTrace_norm)

local notation "vol" => (volume : Measure ℝ)
local notation "volPair" => (Measure.prod vol vol)
local notation "Line" => (Lp ℂ 2 vol)

private def inversePower (N : ℝ) (k : ℕ) : ℝ → ℂ :=
  (Ioi N).indicator fun v => ((v : ℂ) ^ k)⁻¹

private theorem real_inversePower_integrable {N : ℝ} (hN : 0 < N) {k : ℕ} (hk : 1 < k) :
    IntegrableOn (fun v : ℝ => (v ^ k)⁻¹) (Ioi N) := by
  have he : -(k : ℝ) < -1 := neg_lt_neg (by exact_mod_cast hk : (1 : ℝ) < (k : ℝ))
  refine (integrableOn_Ioi_rpow_of_lt he hN).congr_fun (fun v hv => ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_neg (hN.trans hv).le, Real.rpow_natCast]

private theorem real_inversePower_integral {N : ℝ} (hN : 0 < N) {k : ℕ} (hk : 1 < k) :
    (∫ v : ℝ in Ioi N, (v ^ k)⁻¹) = -(N ^ ((k : ℝ) - 1))⁻¹ / (1 - (k : ℝ)) := by
  have he : -(k : ℝ) < -1 := neg_lt_neg (by exact_mod_cast hk : (1 : ℝ) < (k : ℝ))
  calc
    _ = ∫ v : ℝ in Ioi N, v ^ (-(k : ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v hv
      dsimp only
      rw [Real.rpow_neg (hN.trans hv).le, Real.rpow_natCast]
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt he hN, show -(k : ℝ) + 1 = -((k : ℝ) - 1) by ring,
        Real.rpow_neg hN.le, neg_sub]

private theorem inversePower_memLp {N : ℝ} (hN : 0 < N) {k : ℕ} (hk : 0 < k) :
    MemLp (inversePower N k) 2 vol := by
  have hm : Measurable (inversePower N k) := by
    unfold inversePower
    apply Measurable.indicator _ measurableSet_Ioi
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  have hi : Integrable ((Ioi N).indicator fun v : ℝ => (v ^ (k + k))⁻¹) vol :=
    (integrable_indicator_iff measurableSet_Ioi).2
      (real_inversePower_integrable hN (show 1 < k + k by omega))
  apply hi.congr
  apply Filter.Eventually.of_forall
  intro v
  by_cases hv : v ∈ Ioi N
  · have hv₀ : 0 < v := hN.trans hv
    simp [inversePower, hv, norm_inv, norm_pow, Complex.norm_real, abs_of_pos hv₀,
      pow_add, pow_two]
  · simp [inversePower, hv]

private theorem inversePower_inner {N : ℝ} (hN : 0 < N) {j k : ℕ}
    (hj : 0 < j) (hk : 0 < k) :
    ⟪(inversePower_memLp hN hj).toLp _, (inversePower_memLp hN hk).toLp _⟫_ℂ =
      Complex.ofReal (∫ v : ℝ in Ioi N, (v ^ (j + k))⁻¹) := by
  rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [(inversePower_memLp hN hj).coeFn_toLp,
    (inversePower_memLp hN hk).coeFn_toLp] with v hvj hvk
  rw [hvj, hvk]
  by_cases hv : v ∈ Ioi N
  · simp [inversePower, hv, RCLike.inner_apply, ← Complex.ofReal_pow,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, pow_add, mul_comm]
  · simp [inversePower, hv]

private theorem inversePower_toLp_star {N : ℝ} {k : ℕ} (h : MemLp (inversePower N k) 2 vol) :
    h.star.toLp (star (inversePower N k)) = h.toLp (inversePower N k) := by
  apply Lp.ext
  filter_upwards [h.star.coeFn_toLp, h.coeFn_toLp] with v hv₁ hv₂
  rw [hv₁, hv₂]
  by_cases hv : v ∈ Ioi N <;> simp [Pi.star_apply, inversePower, hv]

private theorem separated_memLp {u v : ℝ → ℂ} (hu : MemLp u 2 vol) (hv : MemLp v 2 vol) :
    MemLp (fun p : ℝ × ℝ => u p.1 * v p.2) 2 volPair := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => u p.1 * v p.2) volPair :=
    hu.aestronglyMeasurable.comp_fst.mul hv.aestronglyMeasurable.comp_snd
  rw [memLp_two_iff_integrable_sq_norm hm]
  simpa only [norm_mul, mul_pow] using
    ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu).mul_prod
      ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv)

private theorem separated_op {u v : ℝ → ℂ} (hu : MemLp u 2 vol) (hv : MemLp v 2 vol) :
    integralKernelOp vol _ (separated_memLp hu hv) =
      (rankOneTrace (hu.toLp u) (hv.star.toLp (star v))).1 := by
  ext1 f
  apply Lp.ext
  filter_upwards [integralKernelOp_ae vol _ (separated_memLp hu hv) f,
    rankOneTrace_ae hu hv f] with x hx hy
  rw [hx, hy]
  simp_rw [mul_assoc, integral_const_mul]

private theorem kernel_add {K L : ℝ × ℝ → ℂ} (hK : MemLp K 2 volPair)
    (hL : MemLp L 2 volPair) :
    integralKernelOp vol (K + L) (hK.add hL) =
      integralKernelOp vol K hK + integralKernelOp vol L hL := by
  let kernels : Fin 2 → ℝ × ℝ → ℂ := ![K, L]
  have hm (j : Fin 2) : MemLp (kernels j) 2 volPair := by
    fin_cases j
    · exact hK
    · exact hL
  have eq : (K + L) =ᵐ[volPair] fun p => ∑ j, (1 : ℂ) * kernels j p :=
    .of_forall fun p => by simp [kernels, Fin.sum_univ_two]
  calc
    _ = integralKernelOp vol _ ((hK.add hL).ae_eq eq) :=
      integralKernelOp_congr_ae vol _ _ eq
    _ = _ := by
      rw [kernelOp_weighted_sum kernels hm (fun _ => 1) ((hK.add hL).ae_eq eq)]
      simp only [Fin.sum_univ_two, one_smul]
      rfl

private def shift (a : ℝ) (u : ℝ) : ℂ := (u : ℂ) + Complex.I * (a : ℂ)

private theorem shift_norm_le {a m u : ℝ} (hu : u ∈ Ioo 0 m) :
    ‖shift a u‖ ≤ Real.sqrt (a ^ 2 + m ^ 2) := by
  change 0 < u ∧ u < m at hu
  have hsq : ‖shift a u‖ ^ 2 = u ^ 2 + a ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [shift, Complex.mul_re, Complex.mul_im, pow_two]
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + m ^ 2),
    Real.sqrt_nonneg (a ^ 2 + m ^ 2), norm_nonneg (shift a u),
    mul_nonneg (sub_nonneg.mpr hu.2.le) (show 0 ≤ m + u by linarith)]

private theorem supported_inverse_bound {N : ℝ} (hN : 0 < N) (v : ℝ) :
    ‖inversePower N 1 v‖ ≤ N⁻¹ := by
  by_cases hv : v ∈ Ioi N
  · simpa [inversePower, hv, norm_inv, Complex.norm_real, abs_of_pos (hN.trans hv)] using
      inv_anti₀ hN hv.le
  · simp [inversePower, hv, hN.le]

set_option maxHeartbeats 800000 in
private theorem rankTwo_remainder {a m N : ℝ} (ha : 0 < a) (hm : 0 < m) (hN : 0 < N)
    (hτ : Real.sqrt (a ^ 2 + m ^ 2) / N ≤ 1 / 2)
    (hK : MemLp (tailKernel a m (Ioi N)) 2 volPair)
    (hT : IsTraceClass (integralKernelOp vol (tailKernel a m (Ioi N)) hK))
    (hu : MemLp (rowConstant m) 2 vol) (hw : MemLp (rowCoordinate m) 2 vol)
    (hq : MemLp (fun v => (a : ℂ) * inversePower N 2 v +
      Complex.I * inversePower N 1 v) 2 vol)
    (hp : MemLp (fun v => -inversePower N 2 v) 2 vol) :
    ‖TraceClass.ofOperator _ hT -
      (rankOneTrace (hu.toLp _) (hq.star.toLp _) +
       rankOneTrace (hw.toLp _) (hp.star.toLp _))‖ ≤
      Real.sqrt (m / N) * ((a ^ 2 + m ^ 2) / N ^ 2) := by
  let K := tailKernel a m (Ioi N)
  let q := fun v => (a : ℂ) * inversePower N 2 v + Complex.I * inversePower N 1 v
  let p := fun v => -inversePower N 2 v
  let L := fun xy : ℝ × ℝ => rowConstant m xy.1 * q xy.2
  let M := fun xy : ℝ × ℝ => rowCoordinate m xy.1 * p xy.2
  let R := K - (L + M)
  have hL : MemLp L 2 volPair := separated_memLp hu hq
  have hM : MemLp M 2 volPair := separated_memLp hw hp
  have hR : MemLp R 2 volPair := hK.sub (hL.add hM)
  let C := Real.sqrt (a ^ 2 + m ^ 2)
  let z := (Ioo 0 m).indicator (shift a)
  let b := inversePower N 1
  have hzbd (x : ℝ) : ‖z x‖ ≤ C := by
    by_cases hx : x ∈ Ioo 0 m
    · simpa [z, hx, C] using shift_norm_le (a := a) hx
    · simp [z, hx, C]
  have hzm : Measurable z := by
    unfold z shift
    apply Measurable.indicator _ measurableSet_Ioo
    fun_prop
  have hbm : Measurable b := by
    unfold b inversePower
    apply Measurable.indicator _ measurableSet_Ioi
    fun_prop
  have hz : MemLp z ∞ vol := memLp_top_of_bound hzm.aestronglyMeasurable C (.of_forall hzbd)
  have hb : MemLp b ∞ vol :=
    memLp_top_of_bound hbm.aestronglyMeasurable N⁻¹ (.of_forall (supported_inverse_bound hN))
  let A := mulOp vol z hz
  let B := mulOp vol b hb
  have hA : ‖A‖ ≤ C := multiplier_norm (Real.sqrt_nonneg _) hz hzbd
  have hB : ‖B‖ ≤ N⁻¹ := multiplier_norm (by positivity) hb (supported_inverse_bound hN)
  let u₂ := fun x => Complex.I * (z x) ^ 2
  let v₂ := inversePower N 3
  have hv₂ : MemLp v₂ 2 vol := inversePower_memLp hN (by decide)
  have hu₂bd (x : ℝ) : ‖u₂ x‖ ≤ ‖(C ^ 2 : ℝ) • rowConstant m x‖ := by
    by_cases hx : x ∈ Ioo 0 m
    · have h := pow_le_pow_left₀ (norm_nonneg _) (hzbd x) 2
      simpa [u₂, rowConstant, hx, norm_mul, norm_pow, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg C)] using h
    · simp [u₂, z, rowConstant, hx]
  have hu₂ : MemLp u₂ 2 vol :=
    (hu.const_smul (C ^ 2)).norm.mono' (by unfold u₂; fun_prop) (.of_forall hu₂bd)
  let H₂ := rankOneTrace (hu₂.toLp _) (hv₂.star.toLp _)
  let WR := fun xy : ℝ × ℝ => z xy.1 * R xy * b xy.2
  obtain ⟨hWR, hARB⟩ : ∃ h : MemLp WR 2 volPair,
      A * integralKernelOp vol R hR * B = integralKernelOp vol WR h :=
    ⟨_, integralKernelOp_mulOp_both vol R hR z b hz hb⟩
  have hKO : integralKernelOp vol K hK =
      integralKernelOp vol R hR + (integralKernelOp vol L hL + integralKernelOp vol M hM) := by
    have he : K =ᵐ[volPair] R + (L + M) := .of_forall fun xy => by
      change K xy = K xy - (L xy + M xy) + (L xy + M xy)
      ring
    rw [integralKernelOp_congr_ae vol hK (hR.add (hL.add hM)) he, kernel_add hR (hL.add hM), kernel_add hL hM]
  let D := TraceClass.ofOperator _ hT -
    (rankOneTrace (hu.toLp _) (hq.star.toLp _) + rankOneTrace (hw.toLp _) (hp.star.toLp _))
  have hD : D.1 = integralKernelOp vol R hR := by
    change integralKernelOp vol K hK - _ = _
    rw [hKO, separated_op hu hq, separated_op hw hp]
    exact add_sub_cancel_right _ _
  have hresolve : (R + WR) =ᵐ[volPair] fun xy => u₂ xy.1 * v₂ xy.2 := by
    refine .of_forall fun ⟨x, y⟩ => ?_
    by_cases hx : x ∈ Ioo 0 m <;> by_cases hy : y ∈ Ioi N
    · have hxy : (x, y) ∈ Ioo 0 m ×ˢ Ioi N := ⟨hx, hy⟩
      have hden : denom a x y ≠ 0 := by
        intro hh
        have hd := denom_re a x y
        rw [hh, Complex.zero_re] at hd
        exact ha.ne' hd.symm
      have hy₀ : (y : ℂ) ≠ 0 := by exact_mod_cast (hN.trans hy).ne'
      simp only [Pi.add_apply, Pi.sub_apply, R, WR, K, L, M, q, p, u₂, v₂, z, b, tailKernel,
        rowConstant, rowCoordinate, inversePower, indicator_of_mem hxy, indicator_of_mem hx,
        indicator_of_mem hy, one_mul, pow_one]
      have hdenom : denom a x y = -Complex.I * ((y : ℂ) + shift a x) := by
        unfold denom shift
        linear_combination (a : ℂ) * Complex.I_sq
      field_simp [hy₀, hden]
      rw [hdenom]
      unfold shift
      ring_nf
      simp [Complex.I_sq]
      ring
    all_goals
      have hxy : (x, y) ∉ Ioo 0 m ×ˢ Ioi N := by
        rw [mem_prod]
        tauto
      simp only [Pi.add_apply, Pi.sub_apply, R, WR, K, L, M, q, p, u₂, v₂, z, b,
        tailKernel, rowConstant, rowCoordinate, inversePower, indicator_of_notMem hxy,
        indicator_apply, hx, hy, ite_true, ite_false, mul_zero, zero_mul, add_zero,
        sub_zero, neg_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      all_goals norm_num
  let E := TraceClass.ofOperator (A * D.1 * B)
    (isTraceClass_mul_mul (TraceClass.isTraceClass_coe D))
  have hDE : D + E = H₂ := by
    apply Subtype.ext
    change D.1 + A * D.1 * B = _
    rw [hD, hARB, ← kernel_add hR hWR,
      integralKernelOp_congr_ae vol _ (separated_memLp hu₂ hv₂) hresolve, separated_op hu₂ hv₂]
  have hE : ‖E‖ ≤ (C / N) * ‖D‖ := by
    rw [TraceClass.norm_eq_traceNorm E]
    calc
      _ ≤ ‖A‖ * ‖D‖ * ‖B‖ := by
        rw [TraceClass.norm_eq_traceNorm D]
        exact traceNorm_mul_mul_le (TraceClass.isTraceClass_coe D) _
      _ ≤ C * ‖D‖ * N⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) hB (norm_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have hDnorm : ‖D‖ ≤ 2 * ‖H₂‖ := by
    have hτ' : C / N ≤ 1 / 2 := hτ
    have he : ‖D‖ ≤ ‖H₂‖ + ‖E‖ := by
      rw [eq_sub_of_add_eq hDE]
      exact norm_sub_le H₂ E
    have hsmall : ‖E‖ ≤ (1 / 2 : ℝ) * ‖D‖ :=
      hE.trans (mul_le_mul_of_nonneg_right hτ' (norm_nonneg D))
    linarith only [he, hsmall]
  have hOut : ‖hu₂.toLp u₂‖ ≤ C ^ 2 * Real.sqrt m := by
    obtain ⟨_, hrow⟩ := rowConstant_norm hm.le
    calc
      _ ≤ ‖(C ^ 2 : ℝ) • hu.toLp (rowConstant m)‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [hu₂.coeFn_toLp, hu.coeFn_toLp,
          Lp.coeFn_smul (C ^ 2 : ℝ) (hu.toLp (rowConstant m))] with x hx hy hs
        simpa only [hx, hs, Pi.smul_apply, hy] using hu₂bd x
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg C), hrow]
  have hInSq : ‖hv₂.star.toLp (star v₂)‖ ^ 2 = 1 / (5 * N ^ 5) := by
    rw [inversePower_toLp_star]
    have h : ⟪hv₂.toLp v₂, hv₂.toLp v₂⟫_ℂ =
        Complex.ofReal (1 / (5 * N ^ 5)) := by
      rw [inversePower_inner hN (by decide) (by decide), real_inversePower_integral hN (by decide)]
      norm_num [show N ^ (5 : ℝ) = N ^ (5 : ℕ) by exact Real.rpow_natCast N 5,
        div_eq_mul_inv, mul_inv, mul_comm]
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] using congrArg Complex.re h
  have hIn : 2 * ‖hv₂.star.toLp (star v₂)‖ ≤ (Real.sqrt N * N ^ 2)⁻¹ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, hInSq, inv_pow, mul_pow, Real.sq_sqrt hN.le, ← pow_mul]
    field_simp
    norm_num
    nlinarith only [pow_nonneg hN.le 4]
  change ‖D‖ ≤ _
  refine hDnorm.trans ?_
  dsimp only [H₂]
  rw [rankOneTrace_norm]
  calc
    _ = ‖hu₂.toLp u₂‖ * (2 * ‖hv₂.star.toLp (star v₂)‖) := by ring
    _ ≤ (C ^ 2 * Real.sqrt m) * (Real.sqrt N * N ^ 2)⁻¹ :=
      mul_le_mul hOut hIn (by positivity) (by positivity)
    _ = _ := by
      rw [Real.sqrt_div hm.le, show C ^ 2 = a ^ 2 + m ^ 2 from Real.sq_sqrt (by positivity)]
      ring

private theorem approximation_norm_sq {a m N : ℝ} (hm : 0 < m) (hN : 0 < N)
    (hu : MemLp (rowConstant m) 2 vol) (hw : MemLp (rowCoordinate m) 2 vol)
    (hq : MemLp (fun v => (a : ℂ) * inversePower N 2 v +
      Complex.I * inversePower N 1 v) 2 vol)
    (hp : MemLp (fun v => -inversePower N 2 v) 2 vol) :
    ‖rankOneTrace (hu.toLp _) (hq.star.toLp _) +
      rankOneTrace (hw.toLp _) (hp.star.toLp _)‖ ^ 2 =
      (m / N) * (1 - m / N / 3 + (m / N) ^ 2 / 9 + (a / N) ^ 2 / 3) := by
  let hg := inversePower_memLp hN (k := 1) (by decide)
  let hh := inversePower_memLp hN (k := 2) (by decide)
  let g := hg.toLp _
  let h := hh.toLp _
  let q := hq.star.toLp _
  let p := hp.star.toLp _
  let p₁ := (-Complex.I) • p
  have hq' : q = (a : ℂ) • h + (-Complex.I) • g := by
    apply Lp.ext
    have hqRep := hq.star.coeFn_toLp
    have hhRep := hh.coeFn_toLp
    have hgRep := hg.coeFn_toLp
    filter_upwards [hqRep, hhRep, hgRep,
      Lp.coeFn_add ((a : ℂ) • h) ((-Complex.I) • g),
      Lp.coeFn_smul (a : ℂ) h, Lp.coeFn_smul (-Complex.I) g] with v hqv hhv hgv hv ha hi
    rw [hv]
    change q v = ((a : ℂ) • h) v + ((-Complex.I) • g) v
    rw [ha, hi]
    rw [show q v = _ from hqv]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show h v = inversePower N 2 v from hhv, show g v = inversePower N 1 v from hgv]
    by_cases hv : v ∈ Ioi N <;> simp [Pi.star_apply, inversePower, hv]
  have hp' : p = -h := by
    apply Lp.ext
    filter_upwards [hp.star.coeFn_toLp, hh.coeFn_toLp, Lp.coeFn_neg h] with v hpv hhv hv
    rw [hv]
    rw [show p v = _ from hpv]
    simp only [Pi.neg_apply]
    rw [show h v = inversePower N 2 v from hhv]
    by_cases hv : v ∈ Ioi N <;> simp [Pi.star_apply, inversePower, hv]
  have hp₁ : p₁ = Complex.I • h := by
    dsimp only [p₁]
    rw [hp', smul_neg, neg_smul, neg_neg]
  have hgg : ⟪g, g⟫_ℂ = ((1 / N : ℝ) : ℂ) := by
    rw [inversePower_inner hN (by decide) (by decide), real_inversePower_integral hN (by decide)]
    norm_num
  have hgh : ⟪g, h⟫_ℂ = ((1 / (2 * N ^ 2) : ℝ) : ℂ) := by
    rw [inversePower_inner hN (by decide) (by decide), real_inversePower_integral hN (by decide)]
    norm_num [Real.rpow_two, div_eq_mul_inv, mul_inv, mul_comm]
  have hhg : ⟪h, g⟫_ℂ = ((1 / (2 * N ^ 2) : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hgh, Complex.conj_ofReal]
  have hhh : ⟪h, h⟫_ℂ = ((1 / (3 * N ^ 3) : ℝ) : ℂ) := by
    rw [inversePower_inner hN (by decide) (by decide), real_inversePower_integral hN (by decide)]
    norm_num [show N ^ (3 : ℝ) = N ^ (3 : ℕ) by exact Real.rpow_natCast N 3,
      div_eq_mul_inv, mul_inv, mul_comm]
  have hqSq : ‖q‖ ^ 2 = 1 / N + a ^ 2 / (3 * N ^ 3) := by
    have eq : (⟪q, q⟫_ℂ).re = 1 / N + a ^ 2 / (3 * N ^ 3) := by
      rw [hq', inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, hgg, hgh, hhg, hhh, Complex.conj_ofReal,
        map_neg, Complex.conj_I, neg_neg, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
        Complex.neg_im]
      ring
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] using eq
  have hpSq : ‖p₁‖ ^ 2 = 1 / (3 * N ^ 3) := by
    have eq : (⟪p₁, p₁⟫_ℂ).re = 1 / (3 * N ^ 3) := by
      rw [hp₁, inner_smul_left, inner_smul_right, hhh]
      simp only [Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] using eq
  have hqp : ⟪q, p₁⟫_ℂ = -((1 / (2 * N ^ 2) : ℝ) : ℂ) +
      Complex.I * ((a / (3 * N ^ 3) : ℝ) : ℂ) := by
    rw [hq', hp₁, inner_add_left]
    simp only [inner_smul_left, inner_smul_right, hgh, hhh, Complex.conj_ofReal,
      map_neg, Complex.conj_I, neg_neg]
    push_cast
    linear_combination ((2 * (N : ℂ) ^ 2)⁻¹) * Complex.I_sq
  have hRe : (⟪q, p₁⟫_ℂ).re = -1 / (2 * N ^ 2) := by
    rw [hqp]
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero,
      neg_div]
  have hDet : m ^ 4 / 12 * (‖q‖ ^ 2 * ‖p₁‖ ^ 2 - ‖⟪q, p₁⟫_ℂ‖ ^ 2) =
      ((m / N) ^ 2 / 12) ^ 2 := by
    rw [hqSq, hpSq, hqp, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, zero_add, one_mul,
      neg_zero, add_zero]
    field_simp [hN.ne']
    ring
  have hF := CauchyCornerThinCorrection.Rows.actual_rows_traceNorm_sq hm hu hw q p
  change _ = m * ‖q‖ ^ 2 + m ^ 2 * (⟪q, p₁⟫_ℂ).re + m ^ 3 / 3 * ‖p₁‖ ^ 2 +
    2 * Real.sqrt (m ^ 4 / 12 * (‖q‖ ^ 2 * ‖p₁‖ ^ 2 - ‖⟪q, p₁⟫_ℂ‖ ^ 2)) at hF
  rw [hF, hDet, Real.sqrt_sq (by positivity), hqSq, hpSq, hRe]
  field_simp [hN.ne']
  ring

/-- The full trace norm of the distant Cauchy tail has first relative correction
`-m / (6 * N)`, with a quadratic error uniform in the short-width and regularizer ratios. -/
theorem cauchy_corner_far_tail_correction (a m N : ℝ) (ha : 0 < a) (hm : 0 < m)
    (hN : 0 < N) (hτ : Real.sqrt (a ^ 2 + m ^ 2) / N ≤ 1 / 2) :
    ∃ (hK : MemLp (tailKernel a m (Ioi N)) 2 volPair)
      (hT : IsTraceClass (integralKernelOp vol (tailKernel a m (Ioi N)) hK)),
      |traceNorm (integralKernelOp vol (tailKernel a m (Ioi N)) hK) hT /
          Real.sqrt (m / N) - (1 - m / (6 * N))| ≤ (4 / 3) * (a ^ 2 + m ^ 2) / N ^ 2 := by
  obtain ⟨hK, hT, _⟩ := cauchy_corner_tail_trace a m N (Ioi N) ha hm.le hN.le
    measurableSet_Ioi Subset.rfl
  obtain ⟨hu, _⟩ := rowConstant_norm hm.le
  obtain ⟨hw, _⟩ := rowCoordinate_norm hm.le
  let hg := inversePower_memLp hN (k := 1) (by decide)
  let hh := inversePower_memLp hN (k := 2) (by decide)
  have hq : MemLp (fun v => (a : ℂ) * inversePower N 2 v +
      Complex.I * inversePower N 1 v) 2 vol :=
    (hh.const_smul (a : ℂ)).add (hg.const_smul Complex.I)
  have hp : MemLp (fun v => -inversePower N 2 v) 2 vol := hh.neg
  let W := TraceClass.ofOperator _ hT
  let F := rankOneTrace (hu.toLp _) (hq.star.toLp _) + rankOneTrace (hw.toLp _) (hp.star.toLp _)
  let r := m / N
  let b := a / N
  let c := 1 - r / 6
  let s := Real.sqrt r
  let x := ‖F‖ / s
  have hr : 0 < r := div_pos hm hN
  have hs : 0 < s := Real.sqrt_pos.2 hr
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hdiff : |‖W‖ / s - x| ≤ r ^ 2 + b ^ 2 := by
    change |‖W‖ / s - ‖F‖ / s| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hs]
    apply (div_le_iff₀ hs).2
    calc
      _ ≤ ‖W - F‖ := abs_norm_sub_norm_le W F
      _ ≤ s * ((a ^ 2 + m ^ 2) / N ^ 2) := rankTwo_remainder ha hm hN hτ hK hT hu hw hq hp
      _ = (r ^ 2 + b ^ 2) * s := by dsimp [r, b]; ring
  have hrτ : r ≤ 1 / 2 := by
    apply le_trans _ hτ
    apply div_le_div_of_nonneg_right _ hN.le
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg a]
  have hc : 11 / 12 ≤ c := by dsimp [c]; linarith
  have hxSq : x ^ 2 = 1 - r / 3 + r ^ 2 / 9 + b ^ 2 / 3 := by
    dsimp only [x]
    rw [div_pow, Real.sq_sqrt hr.le, approximation_norm_sq hm hN hu hw hq hp]
    exact mul_div_cancel_left₀ _ hr.ne'
  have hgap : x ^ 2 - c ^ 2 = r ^ 2 / 12 + b ^ 2 / 3 := by
    rw [hxSq]
    dsimp [c]
    ring
  have hcx : c ≤ x := by
    apply le_of_sq_le_sq _ hx
    linarith [sq_nonneg r, sq_nonneg b]
  have hlinear : |x - c| ≤ (r ^ 2 + b ^ 2) / 3 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hcx)]
    have hxc : 1 ≤ x + c := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hcx) (sub_nonneg.mpr hxc), sq_nonneg r]
  refine ⟨hK, hT, ?_⟩
  change |‖W‖ / s - (1 - m / (6 * N))| ≤ _
  rw [show 1 - m / (6 * N) = c by dsimp [c, r]; ring,
    show ‖W‖ / s - c = (‖W‖ / s - x) + (x - c) by ring]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ (r ^ 2 + b ^ 2) + (r ^ 2 + b ^ 2) / 3 := add_le_add hdiff hlinear
    _ = _ := by dsimp [r, b]; ring

end D5.S3.Analytic.Fourier.CauchyCornerTailCorrection
