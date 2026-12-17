/- GID: D5/S3/Analytic/Fourier/CauchyCompoundOperator
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompoundOperator
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Compact Cauchy compound operators, positive Perron pairs, and strict spectral chords. -/

import D5.S3.Analytic.Fourier.CauchyCompoundBounds
import D5.S3.Analytic.Fourier.CauchyCompoundSharpness
import D5.S3.Quantum.Analysis.NullConeGravity.NullDiamondKernelHS
import D5.S3.Quantum.Analysis.TraceClass.Compact
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.MeasureTheory.Function.LpOrder

/-! # Compact operators of the continued Cauchy compounds -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Fourier.CauchyCompoundOperator

open MeasureTheory Set Filter
open CauchyCompoundMoment CauchyCompoundBounds CauchyCompoundSharpness
open D5.S3.Arith.Lattices.HilbertSmith.CauchyDeterminant
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

variable {k : ℕ}

/-- The exact integral operator on complex L² of the ordered chamber. -/
def continuedCauchyCompoundOp (k : ℕ) {N m b : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) : Lp ℂ 2 (compoundMeasure k m) →L[ℂ] Lp ℂ 2 (compoundMeasure k m) :=
  NullConeGravity.integralKernelOp _ (fun p => (continuedCauchyCompound N b p.1 p.2 : ℂ))
    (continuedCauchyCompound_memLp hN hm hb)

/-- The operator acts by integrating the determinant against the input. -/
theorem continuedCauchyCompoundOp_ae {N m b : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) (f : Lp ℂ 2 (compoundMeasure k m)) :
    (continuedCauchyCompoundOp k hN hm hb f : (Fin k → ℝ) → ℂ) =ᵐ[compoundMeasure k m]
      fun U => ∫ X, (continuedCauchyCompound N b U X : ℂ) * f X ∂compoundMeasure k m :=
  NullConeGravity.integralKernelOp_ae _ _ _ f

/-- The continued Cauchy compound is a compact complex L² operator. -/
theorem continuedCauchyCompoundOp_isCompact {N m b : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) : IsCompactOperator (continuedCauchyCompoundOp k hN hm hb) :=
  HilbertSchmidt.isCompactOperator_of_isHilbertSchmidt
    (NullConeGravity.integralKernelOp_hilbertSchmidt _ _ _)

private theorem compound_swap {N b : ℝ} (U X : Fin k → ℝ) :
    continuedCauchyCompound N b X U = continuedCauchyCompound N (-b) U X := by
  unfold continuedCauchyCompound
  rw [← Matrix.det_transpose (Matrix.of fun (i j : Fin k) => continuedCauchy N b (X i) (U j))]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, continuedCauchy,
    sub_neg_eq_add, ← sub_eq_add_neg]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by rw [mul_comm]

/-- Transposing the real kernel reverses the signed parameter, so the adjoint
of the operator at `b` is the operator at `-b`. -/
theorem continuedCauchyCompoundOp_adjoint {N m b : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) :
    (continuedCauchyCompoundOp k hN hm hb).adjoint =
      continuedCauchyCompoundOp k hN hm
        (show -b ∈ Icc (-N) N from ⟨by linarith [hb.2], by linarith [hb.1]⟩) := by
  unfold continuedCauchyCompoundOp
  rw [NullConeGravity.integralKernelOp_adjoint]
  apply NullConeGravity.integralKernelOp_congr_ae
  refine ae_of_all _ fun p => ?_
  change conj (↑(continuedCauchyCompound N b p.2 p.1) : ℂ) =
    ↑(continuedCauchyCompound N (-b) p.1 p.2)
  rw [Complex.conj_ofReal, compound_swap]

/-- Complex L² vectors represented almost everywhere by real nonnegative values. -/
def realPositiveCone {α : Type*} [MeasurableSpace α] (μ : Measure α) : Set (Lp ℂ 2 μ) :=
  {f | ∀ᵐ x ∂μ, (f x).im = 0 ∧ 0 ≤ (f x).re}

/-- The real positive cone is closed in the complex L² norm. -/
theorem isClosed_realPositiveCone {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    IsClosed (realPositiveCone μ) := by
  apply IsSeqClosed.isClosed
  intro f g hf hfg
  have hscalar : IsClosed {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hfg).exists_seq_tendsto_ae
  change ∀ n, ∀ᵐ x ∂μ, (f n x).im = 0 ∧ 0 ≤ (f n x).re at hf
  filter_upwards [countable_iInter_mem.mpr hf, hφ] with x hx hlim
  exact hscalar.mem_of_tendsto hlim (Eventually.of_forall fun n => Set.mem_iInter.mp hx (φ n))

private theorem chamber_ae (m : ℝ) : ∀ᵐ U ∂compoundMeasure k m, U ∈ orderedChamber m :=
  ae_restrict_mem (orderedChamber_open m).measurableSet

private theorem compound_row_integrable {N m b : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) (f : Lp ℂ 2 (compoundMeasure k m)) :
    ∀ᵐ U ∂compoundMeasure k m,
      Integrable (fun X => (continuedCauchyCompound N b U X : ℂ) * f X) (compoundMeasure k m) := by
  have hK := continuedCauchyCompound_memLp (k := k) hN hm hb
  have hsq := (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).mp hK
  filter_upwards [hK.aestronglyMeasurable.prodMk_left, hsq.prod_right_ae] with U hmeas hint
  exact ((memLp_two_iff_integrable_sq_norm hmeas).mpr hint).integrable_mul (Lp.memLp f)

private theorem compound_row_real_nonneg {N m b : ℝ} (hk : 0 < k) (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) {f : Lp ℂ 2 (compoundMeasure k m)}
    (hf : f ∈ realPositiveCone (compoundMeasure k m)) {U : Fin k → ℝ}
    (hU : U ∈ orderedChamber m) :
    ∀ᵐ X ∂compoundMeasure k m,
      ((continuedCauchyCompound N b U X : ℂ) * f X).im = 0 ∧
      0 ≤ ((continuedCauchyCompound N b U X : ℂ) * f X).re := by
  filter_upwards [hf, chamber_ae (k := k) m] with X hX hch
  simp [Complex.mul_im, Complex.mul_re, hX.1,
    mul_nonneg (continuedCauchyCompound_pos hk hN hm hb hU hch).le hX.2]

/-- The exact closed-interval determinant operator preserves the real positive cone. -/
theorem continuedCauchyCompoundOp_preservesCone {N m b : ℝ} (hk : 0 < k) (hN : 0 < N)
    (hm : 0 < m) (hb : b ∈ Icc (-N) N) {f : Lp ℂ 2 (compoundMeasure k m)}
    (hf : f ∈ realPositiveCone (compoundMeasure k m)) :
    continuedCauchyCompoundOp k hN hm hb f ∈ realPositiveCone (compoundMeasure k m) := by
  filter_upwards [continuedCauchyCompoundOp_ae hN hm hb f, compound_row_integrable hN hm hb f,
    chamber_ae (k := k) m] with U heq hint hU
  have hrow := compound_row_real_nonneg hk hN hm hb hf hU
  rw [heq, ← RCLike.im_to_complex, ← integral_im hint,
    ← RCLike.re_to_complex, ← integral_re hint]
  exact ⟨by simpa using integral_congr_ae (hrow.mono fun _ h => h.1),
    integral_nonneg_of_ae (hrow.mono fun _ h => h.2)⟩

/-- Every nonzero real nonnegative input has an almost everywhere strictly positive image. -/
theorem continuedCauchyCompoundOp_improvesCone {N m b : ℝ} (hk : 0 < k) (hN : 0 < N)
    (hm : 0 < m) (hb : b ∈ Icc (-N) N) {f : Lp ℂ 2 (compoundMeasure k m)}
    (hf : f ∈ realPositiveCone (compoundMeasure k m)) (hf₀ : f ≠ 0) :
    ∀ᵐ U ∂compoundMeasure k m,
      (continuedCauchyCompoundOp k hN hm hb f U).im = 0 ∧
      0 < (continuedCauchyCompoundOp k hN hm hb f U).re := by
  filter_upwards [continuedCauchyCompoundOp_preservesCone hk hN hm hb hf,
    continuedCauchyCompoundOp_ae hN hm hb f, compound_row_integrable hN hm hb f,
    chamber_ae (k := k) m] with U hpos heq hint hU
  refine ⟨hpos.1, lt_of_le_of_ne hpos.2 (Ne.symm fun hzero => hf₀ ?_)⟩
  rw [heq, ← RCLike.re_to_complex, ← integral_re hint] at hzero
  have hrow := compound_row_real_nonneg hk hN hm hb hf hU
  have haz := (integral_eq_zero_iff_of_nonneg_ae (hrow.mono fun _ h => h.2) hint.re).mp hzero
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hf, chamber_ae (k := k) m, haz] with X hX hch hz
  have hK := continuedCauchyCompound_pos hk hN hm hb hU hch
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Pi.zero_apply] at hz
  exact Complex.ext ((mul_eq_zero.mp hz).resolve_left hK.ne') hX.1

private theorem vandermonde_memLp {m : ℝ} :
    MemLp (fun U : Fin k → ℝ => ((orderedDifferences U : ℝ) : ℂ)) 2 (compoundMeasure k m) := by
  have hcont : Continuous (fun U : Fin k → ℝ => ((orderedDifferences U : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp differences_continuous
  apply (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
  have hsub : orderedChamber (k := k) m ⊆ Icc 0 (fun _ => m) :=
    fun _ hx => ⟨fun i => (hx.2 i).1.le, fun i => (hx.2 i).2.le⟩
  exact ((hcont.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set hsub

private theorem chamber_measure_pos {m : ℝ} (hm : 0 < m) :
    0 < compoundMeasure k m (orderedChamber m) := by
  have hopen := orderedChamber_open (k := k) m
  have hne : (orderedChamber (k := k) m).Nonempty := by
    obtain ⟨U, hU⟩ := orderedChamber_nonempty (k := k)
    refine ⟨fun i => m * U i, fun i j hij => mul_lt_mul_of_pos_left (hU.1 hij) hm, ?_⟩
    intro i
    exact ⟨mul_pos hm (hU.2 i).1, mul_lt_of_lt_one_right hm (hU.2 i).2⟩
  simpa [compoundMeasure, Measure.restrict_apply hopen.measurableSet] using
    hopen.measure_pos volume hne

/-- The chamber Vandermonde gives a real positive subeigenvector, with a common
positive coefficient for the entire signed interval. -/
theorem continuedCauchyCompoundOp_vandermonde_subinvariant {N m : ℝ} (hk : 0 < k)
    (hN : 0 < N) (hm : 0 < m) :
    ∃ d : ℝ, 0 < d ∧ ∃ g : Lp ℂ 2 (compoundMeasure k m), g ≠ 0 ∧
      (g : (Fin k → ℝ) → ℂ) =ᵐ[compoundMeasure k m] (fun U => ((orderedDifferences U : ℝ) : ℂ)) ∧
      g ∈ realPositiveCone (compoundMeasure k m) ∧
      ∀ b (hb : b ∈ Icc (-N) N),
        continuedCauchyCompoundOp k hN hm hb g - (d : ℂ) • g ∈
          realPositiveCone (compoundMeasure k m) := by
  let μ := compoundMeasure k m
  let g : Lp ℂ 2 μ := vandermonde_memLp.toLp _
  have hg : (g : (Fin k → ℝ) → ℂ) =ᵐ[μ] fun U => ((orderedDifferences U : ℝ) : ℂ) :=
    vandermonde_memLp.coeFn_toLp
  have hgpos : g ∈ realPositiveCone μ := by
    filter_upwards [hg, chamber_ae (k := k) m] with U heq hU
    simp [heq, (differences_pos hU.1).le]
  have hvint : Integrable (fun X : Fin k → ℝ => orderedDifferences X ^ 2) μ := by
    have hv := vandermonde_memLp (k := k) (m := m)
    simpa [Complex.norm_real, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hmass : 0 < ∫ X : Fin k → ℝ, orderedDifferences X ^ 2 ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hvint).mpr
    refine (chamber_measure_pos (k := k) hm).trans_le (measure_mono fun U hU => ?_)
    exact (pow_pos (differences_pos hU.1) 2).ne'
  have hnorm : ‖g‖ ^ 2 = ∫ X : Fin k → ℝ, orderedDifferences X ^ 2 ∂μ := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
    have hint : (∫ X, ⟪g X, g X⟫_ℂ ∂μ) =
        ∫ X : Fin k → ℝ, ((orderedDifferences X ^ 2 : ℝ) : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hg, chamber_ae (k := k) m] with X hX hch
      simp [hX, Complex.norm_real, abs_of_nonneg (differences_pos hch.1).le]
    rw [hint, integral_complex_ofReal]
    rfl
  have hg₀ : g ≠ 0 := by
    intro h
    simp [h] at hnorm
    exact hmass.ne' hnorm.symm
  obtain ⟨c, hc, hbound⟩ := continuedCauchyCompound_vandermonde_lower hk hN hm
  let d := c * ‖g‖ ^ 2
  refine ⟨d, mul_pos hc (by rwa [hnorm]), g, hg₀, hg, hgpos, fun b hb => ?_⟩
  let T := continuedCauchyCompoundOp k hN hm hb
  filter_upwards [Lp.coeFn_sub (T g) ((d : ℂ) • g), Lp.coeFn_smul (d : ℂ) g, hg,
    continuedCauchyCompoundOp_ae hN hm hb g, compound_row_integrable hN hm hb g,
    continuedCauchyCompoundOp_preservesCone hk hN hm hb hgpos, chamber_ae (k := k) m]
    with U hsub hsmul hV heq hint hpos hU
  have hle : c * orderedDifferences U * (∫ X, orderedDifferences X ^ 2 ∂μ) ≤ (T g U).re := by
    rw [heq, ← RCLike.re_to_complex, ← integral_re hint, ← integral_const_mul]
    apply integral_mono_ae (hvint.const_mul _) hint.re
    filter_upwards [hg, chamber_ae (k := k) m] with X hX hch
    have hXpos := (differences_pos hch.1).le
    simpa only [hX, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, pow_two, mul_assoc] using
      mul_le_mul_of_nonneg_right (hbound b hb U hU X hch) hXpos
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hV, smul_eq_mul, ← Complex.ofReal_mul]
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.sub_re,
    Complex.ofReal_re, sub_nonneg]
  exact ⟨hpos.1, by simpa only [d, hnorm, mul_right_comm c] using hle⟩

private theorem cone_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : Lp ℂ 2 μ} (hf : f ∈ realPositiveCone μ) (hg : g ∈ realPositiveCone μ) :
    f + g ∈ realPositiveCone μ := by
  filter_upwards [hf, hg, Lp.coeFn_add f g] with x hx hy heq
  rw [heq, Pi.add_apply]
  simp [hx.1, hy.1, add_nonneg hx.2 hy.2]

private theorem cone_smul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : Lp ℂ 2 μ} {c : ℝ} (hc : 0 ≤ c) (hf : f ∈ realPositiveCone μ) :
    (c : ℂ) • f ∈ realPositiveCone μ := by
  filter_upwards [hf, Lp.coeFn_smul (c : ℂ) f] with x hx heq
  rw [heq, Pi.smul_apply]
  simp [smul_eq_mul, Complex.mul_im, Complex.mul_re, hx.1, mul_nonneg hc hx.2]

private theorem cone_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : Lp ℂ 2 μ} (hf : f ∈ realPositiveCone μ) (hgf : g - f ∈ realPositiveCone μ) :
    ‖f‖ ≤ ‖g‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hf, hgf, Lp.coeFn_sub g f] with x hx hdiff heq
  rw [heq, Pi.sub_apply, Complex.sub_im, Complex.sub_re, hx.1, sub_zero, sub_nonneg] at hdiff
  rw [← Complex.abs_re_eq_norm.mpr hx.1, ← Complex.abs_re_eq_norm.mpr hdiff.1,
    abs_of_nonneg hx.2, abs_of_nonneg (hx.2.trans hdiff.2)]
  exact hdiff.2

private theorem ofReal_le_spectralRadius_of_cone_subinvariant {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : ∀ ⦃f⦄, f ∈ realPositiveCone μ → T f ∈ realPositiveCone μ)
    {g : Lp ℂ 2 μ} (hg : g ∈ realPositiveCone μ) (hg₀ : g ≠ 0)
    {d : ℝ} (hd : 0 ≤ d) (hsub : T g - (d : ℂ) • g ∈ realPositiveCone μ) :
    ENNReal.ofReal d ≤ spectralRadius ℂ T := by
  have hp (n : ℕ) : (T ^ n) g - (↑(d ^ n) : ℂ) • g ∈ realPositiveCone μ := by
    induction n with
    | zero =>
      filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
      simp only [pow_zero, one_apply_eq_self, Complex.ofReal_one, one_smul, sub_self]
      rw [hx]
      simp
    | succ n ih =>
      have h := cone_add (hT ih) (cone_smul (pow_nonneg hd n) hsub)
      simpa only [pow_succ' T, mul_apply_eq_comp, map_sub, map_smul, smul_sub,
        sub_add_sub_cancel, pow_succ d, Complex.ofReal_mul, mul_smul] using h
  have hn (n : ℕ) : d ^ n ≤ ‖T ^ n‖ := by
    have h := (cone_norm_le (cone_smul (pow_nonneg hd n) hg) (hp n)).trans
      ((T ^ n).le_opNorm g)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hd n)] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hg₀)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn₀
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hroot := Real.rpow_le_rpow (pow_nonneg hd n) (hn n) (by positivity : 0 ≤ 1 / (n : ℝ))
  rw [← Real.rpow_natCast_mul hd, mul_one_div, div_self hnpos.ne', Real.rpow_one] at hroot
  exact ENNReal.ofReal_le_ofReal hroot

/-- For each positive compound degree, the radius has a positive lower bound
uniform in the signed parameter on the closed interval. -/
theorem continuedCauchyCompoundOp_spectralRadius_lower {N m : ℝ} (hk : 0 < k) (hN : 0 < N)
    (hm : 0 < m) : ∃ d : ℝ, 0 < d ∧ ∀ b (hb : b ∈ Icc (-N) N),
        ENNReal.ofReal d ≤ spectralRadius ℂ (continuedCauchyCompoundOp k hN hm hb) := by
  obtain ⟨d, hd, g, hg₀, _, hg, hsub⟩ :=
    continuedCauchyCompoundOp_vandermonde_subinvariant hk hN hm
  exact ⟨d, hd, fun b hb => ofReal_le_spectralRadius_of_cone_subinvariant
    (fun _ hf => continuedCauchyCompoundOp_preservesCone hk hN hm hb hf) hg hg₀ hd.le (hsub b hb)⟩

/-- The exact continued determinant operator has strictly positive spectral radius. -/
theorem continuedCauchyCompoundOp_spectralRadius_pos {N m b : ℝ} (hk : 0 < k)
    (hN : 0 < N) (hm : 0 < m) (hb : b ∈ Icc (-N) N) :
    0 < spectralRadius ℂ (continuedCauchyCompoundOp k hN hm hb) := by
  obtain ⟨d, hd, hlower⟩ := continuedCauchyCompoundOp_spectralRadius_lower hk hN hm
  exact (ENNReal.ofReal_pos.mpr hd).trans_le (hlower b hb)

/-- A nonzero complex eigenvalue attains the radius on the entire signed interval. -/
theorem continuedCauchyCompoundOp_peripheralEigenvector {N m b : ℝ} (hk : 0 < k)
    (hN : 0 < N) (hm : 0 < m) (hb : b ∈ Icc (-N) N) :
    ∃ z : ℂ, ∃ f : Lp ℂ 2 (compoundMeasure k m), f ≠ 0 ∧
      (‖z‖₊ : ℝ≥0∞) = spectralRadius ℂ (continuedCauchyCompoundOp k hN hm hb) ∧
      continuedCauchyCompoundOp k hN hm hb f = z • f := by
  let T := continuedCauchyCompoundOp k hN hm hb
  have hrad : 0 < spectralRadius ℂ T :=
    continuedCauchyCompoundOp_spectralRadius_pos hk hN hm hb
  let : Nontrivial (Lp ℂ 2 (compoundMeasure k m)) := by
    obtain ⟨_, _, g, hg, _⟩ := continuedCauchyCompoundOp_vandermonde_subinvariant hk hN hm
    exact ⟨⟨g, 0, hg⟩⟩
  obtain ⟨z, hz, hnorm⟩ := spectrum.exists_nnnorm_eq_spectralRadius T
  have hz₀ : z ≠ 0 := by
    intro heq
    exact hrad.ne' (by simpa [heq] using hnorm.symm)
  have heig := ((continuedCauchyCompoundOp_isCompact hN hm hb).hasEigenvalue_iff_mem_spectrum
    hz₀).mpr hz
  obtain ⟨f, hf⟩ := heig.exists_hasEigenvector
  exact ⟨z, f, hf.2, hnorm, hf.apply_eq_smul⟩

open scoped Topology

/-- Taking the pointwise modulus of an eigenvector gives a real nonnegative
vector whose image dominates its scaling by the modulus of the eigenvalue. -/
theorem continuedCauchyCompoundOp_modulus_subinvariant {N m b : ℝ} (hk : 0 < k)
    (hN : 0 < N) (hm : 0 < m) (hb : b ∈ Icc (-N) N)
    {z : ℂ} {f : Lp ℂ 2 (compoundMeasure k m)} (hf : f ≠ 0)
    (heig : continuedCauchyCompoundOp k hN hm hb f = z • f) :
    ∃ g : Lp ℂ 2 (compoundMeasure k m), g ≠ 0 ∧
      (g : (Fin k → ℝ) → ℂ) =ᵐ[compoundMeasure k m] (fun X => (‖f X‖ : ℂ)) ∧
      g ∈ realPositiveCone (compoundMeasure k m) ∧
      continuedCauchyCompoundOp k hN hm hb g - (‖z‖ : ℂ) • g ∈
        realPositiveCone (compoundMeasure k m) := by
  let μ := compoundMeasure k m
  let T := continuedCauchyCompoundOp k hN hm hb
  have hmLp : MemLp (fun X => (‖f X‖ : ℂ)) 2 μ := (Lp.memLp f).norm.ofReal
  let g : Lp ℂ 2 μ := hmLp.toLp _
  have hg : (g : (Fin k → ℝ) → ℂ) =ᵐ[μ] (fun X => (‖f X‖ : ℂ)) := hmLp.coeFn_toLp
  have hg₀ : g ≠ 0 := by
    intro h
    apply hf
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have hz := Lp.eq_zero_iff_ae_eq_zero.mp h
    filter_upwards [hg, hz] with X hX hzero
    simpa [hX] using hzero
  have hgpos : g ∈ realPositiveCone μ := by
    filter_upwards [hg] with X hX
    simp [hX]
  refine ⟨g, hg₀, hg, hgpos, ?_⟩
  have heig_ae : (T f : (Fin k → ℝ) → ℂ) =ᵐ[μ] (fun X => z * f X) := by
    simpa only [Pi.smul_apply, smul_eq_mul] using heig ▸ Lp.coeFn_smul z f
  filter_upwards [Lp.coeFn_sub (T g) ((‖z‖ : ℂ) • g), Lp.coeFn_smul (‖z‖ : ℂ) g, hg,
    continuedCauchyCompoundOp_ae hN hm hb f, continuedCauchyCompoundOp_ae hN hm hb g,
    compound_row_integrable hN hm hb g, continuedCauchyCompoundOp_preservesCone hk hN hm hb hgpos,
    chamber_ae (k := k) m, heig_ae] with U hsub hsmul hUmod hTf hTg hint hTpos hU hUeig
  have hle : ‖z‖ * ‖f U‖ ≤ (T g U).re := by
    rw [← norm_mul, ← hUeig, hTf, hTg, ← RCLike.re_to_complex, ← integral_re hint]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
    filter_upwards [hg, chamber_ae (k := k) m] with X hX hch
    simp [hX, Complex.norm_real,
      abs_of_nonneg (continuedCauchyCompound_pos hk hN hm hb hU hch).le]
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hUmod, smul_eq_mul, ← Complex.ofReal_mul]
  simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.sub_re,
    Complex.ofReal_re, sub_nonneg] using And.intro hTpos.1 hle

private theorem cone_zero {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    (0 : Lp ℂ 2 μ) ∈ realPositiveCone μ := by
  filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
  change ((0 : Lp ℂ 2 μ) x).im = 0 ∧ 0 ≤ ((0 : Lp ℂ 2 μ) x).re
  rw [show (0 : Lp ℂ 2 μ) x = (0 : α → ℂ) x from hx]
  simp

private theorem cone_power_subinvariant {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : ∀ ⦃f⦄, f ∈ realPositiveCone μ → T f ∈ realPositiveCone μ)
    {h : Lp ℂ 2 μ} {r : ℝ} (hr : 0 ≤ r)
    (hsub : T h - (r : ℂ) • h ∈ realPositiveCone μ) (n : ℕ) :
    (T ^ n) h - (↑(r ^ n) : ℂ) • h ∈ realPositiveCone μ := by
  induction n with
  | zero => simpa using cone_zero μ
  | succ n ih =>
    have hs := cone_add (hT ih) (cone_smul (pow_nonneg hr n) hsub)
    simpa only [pow_succ' T, mul_apply_eq_comp, map_sub, map_smul, smul_sub,
      sub_add_sub_cancel, pow_succ r, Complex.ofReal_mul, mul_smul] using hs

private theorem summable_scaled_powers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hrad : spectralRadius ℂ T = ENNReal.ofReal r) (h : E) :
    Summable (fun n : ℕ => ((((s⁻¹ : ℝ) : ℂ) • T) ^ n) h) := by
  have hs : 0 < s := hr.trans_lt hrs
  obtain ⟨a, hra, has⟩ := exists_between hrs
  have ha : 0 < a := hr.trans_lt hra
  have hlim := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
  rw [hrad] at hlim
  have hroot := hlim.eventually_lt_const
    ((ENNReal.ofReal_lt_ofReal_iff ha).mpr hra)
  have hq : s⁻¹ * a < 1 := by
    rw [inv_mul_eq_div]
    exact (div_lt_one hs).mpr has
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (by positivity) hq).mul_right ‖h‖) ?_
  filter_upwards [hroot, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hbound : ‖T ^ n‖ ≤ a ^ n := by
    have hlt := (ENNReal.ofReal_lt_ofReal_iff ha).mp hn
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hlt.le hnpos.le
    rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hnpos.ne',
      Real.rpow_one, Real.rpow_natCast] at hp
    exact hp
  rw [smul_pow, smul_apply, norm_smul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (((T ^ n).le_opNorm h).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _)))
    (by positivity)

private theorem cone_hasSum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : ℕ → Lp ℂ 2 μ} {v : Lp ℂ 2 μ} (hs : HasSum a v)
    (ha : ∀ n, a n ∈ realPositiveCone μ) : v ∈ realPositiveCone μ := by
  apply (isClosed_realPositiveCone μ).mem_of_tendsto hs
  apply Eventually.of_forall
  intro S
  classical
  induction S using Finset.induction_on with
  | empty => simpa using cone_zero μ
  | insert n S hn ih =>
    rw [Finset.sum_insert hn]
    exact cone_add (ha n) ih

private theorem cone_neumann {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : ∀ ⦃f⦄, f ∈ realPositiveCone μ → T f ∈ realPositiveCone μ)
    {h : Lp ℂ 2 μ} (hh : h ∈ realPositiveCone μ)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hrad : spectralRadius ℂ T = ENNReal.ofReal r)
    (hsub : T h - (r : ℂ) • h ∈ realPositiveCone μ) :
    ∃ F : Lp ℂ 2 μ, ((s : ℂ) • F = T F + h) ∧ F ∈ realPositiveCone μ ∧
      F - (↑((s - r)⁻¹) : ℂ) • h ∈ realPositiveCone μ := by
  have hs : 0 < s := hr.trans_lt hrs
  let B := ((s⁻¹ : ℝ) : ℂ) • T
  let a := fun n : ℕ => (B ^ n) h
  let G := ∑' n, a n
  let F := ((s⁻¹ : ℝ) : ℂ) • G
  have ha : Summable a := summable_scaled_powers T hr hrs hrad h
  have hB : ∀ n, a (n + 1) = B (a n) := fun n => by
    simp only [a, pow_succ', mul_apply_eq_comp]
  have hrec : G = h + B G := by
    have hsplit := ha.tsum_eq_zero_add
    simp only [hB, a, pow_zero, one_apply_eq_self, ← B.map_tsum ha] at hsplit
    exact hsplit
  have hsG : (s : ℂ) • F = G := by
    dsimp only [F]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne',
      Complex.ofReal_one, one_smul]
  have hTF : T F = B G := by simp only [F, B, map_smul, smul_apply]
  refine ⟨F, by rw [hsG, hTF, add_comm]; exact hrec, ?_, ?_⟩
  · apply cone_smul (inv_nonneg.mpr hs.le)
    apply cone_hasSum ha.hasSum
    intro n
    induction n with
    | zero => simpa [a] using hh
    | succ n ih =>
      rw [hB]
      dsimp only [B]
      rw [smul_apply]
      exact cone_smul (inv_nonneg.mpr hs.le) (hT ih)
  · let q := r / s
    have hq₀ : 0 ≤ q := div_nonneg hr hs.le
    have hq₁ : q < 1 := (div_lt_one hs).mpr hrs
    have hgeom : HasSum (fun n : ℕ => q ^ n) (1 - q)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hq₀ hq₁]
      exact (summable_geometric_of_lt_one hq₀ hq₁).hasSum
    have hgeomC : HasSum (fun n : ℕ => (↑(q ^ n) : ℂ)) (↑((1 - q)⁻¹) : ℂ) :=
      Complex.ofRealCLM.hasSum hgeom
    have hdiff : G - (↑((1 - q)⁻¹) : ℂ) • h ∈ realPositiveCone μ := by
      apply cone_hasSum (ha.hasSum.sub (hgeomC.smul_const h))
      intro n
      have hp := cone_smul (pow_nonneg (inv_nonneg.mpr hs.le) n)
        (cone_power_subinvariant hT hr hsub n)
      simpa only [a, B, q, div_eq_mul_inv, smul_pow, smul_apply, smul_sub,
        smul_smul, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow, mul_comm] using hp
    have hfactor : s⁻¹ * (1 - q)⁻¹ = (s - r)⁻¹ := by
      rw [← mul_inv, mul_sub, mul_one, show s * q = r by
        unfold q
        field_simp]
    simpa only [F, smul_sub, smul_smul, ← Complex.ofReal_mul, hfactor] using
      cone_smul (inv_nonneg.mpr hs.le) hdiff

private theorem cone_compact_eigenvector {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hcompact : IsCompactOperator T)
    (hT : ∀ ⦃f⦄, f ∈ realPositiveCone μ → T f ∈ realPositiveCone μ)
    {h : Lp ℂ 2 μ} (hh : h ∈ realPositiveCone μ) (hh₀ : h ≠ 0)
    {r : ℝ} (hr : 0 < r) (hrad : spectralRadius ℂ T = ENNReal.ofReal r)
    (hsub : T h - (r : ℂ) • h ∈ realPositiveCone μ) :
    ∃ v : Lp ℂ 2 μ, ‖v‖ = 1 ∧ v ∈ realPositiveCone μ ∧ T v = (r : ℂ) • v := by
  let s : ℕ → ℝ := fun n => r + 1 / ((n : ℝ) + 1)
  have hs (n : ℕ) : r < s n := lt_add_of_pos_right _ (by positivity)
  have hspos (n : ℕ) : 0 < s n := hr.trans (hs n)
  have hslim : Tendsto s atTop (𝓝 r) := by
    simpa [s] using (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat
  choose F hFeq hFpos hFbound using fun n => cone_neumann hT hh hr.le (hs n) hrad hsub
  have hnorm (n : ℕ) : (s n - r)⁻¹ * ‖h‖ ≤ ‖F n‖ := by
    have hd : 0 ≤ (s n - r)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (hs n).le)
    simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hd] using
      cone_norm_le (cone_smul hd hh) (hFbound n)
  have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hh₀
  have hFnonzero (n : ℕ) : 0 < ‖F n‖ :=
    (mul_pos (inv_pos.mpr (sub_pos.mpr (hs n))) hhpos).trans_le (hnorm n)
  let c : ℕ → ℝ := fun n => ‖F n‖⁻¹
  have hc₀ (n : ℕ) : 0 ≤ c n := inv_nonneg.mpr (norm_nonneg _)
  have hc_le (n : ℕ) : c n ≤ (s n - r) / ‖h‖ := by
    have hd := sub_pos.mpr (hs n)
    have h := (inv_le_inv₀ (hFnonzero n) (mul_pos (inv_pos.mpr hd) hhpos)).mpr (hnorm n)
    simpa only [c, mul_inv, inv_inv, div_eq_mul_inv] using h
  have hclim : Tendsto c atTop (𝓝 0) := by
    apply squeeze_zero hc₀ hc_le
    simpa using (hslim.sub (tendsto_const_nhds (x := r))).div_const ‖h‖
  let v := fun n => (c n : ℂ) • F n
  have hvnorm (n : ℕ) : ‖v n‖ = 1 := by
    change ‖(c n : ℂ) • F n‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hc₀ n)]
    exact inv_mul_cancel₀ (hFnonzero n).ne'
  have hvpos (n : ℕ) : v n ∈ realPositiveCone μ := cone_smul (hc₀ n) (hFpos n)
  have hveq (n : ℕ) : v n = (↑((s n)⁻¹) : ℂ) • (T (v n) + (c n : ℂ) • h) := by
    have heq := congrArg (fun u : Lp ℂ 2 μ => (c n : ℂ) • u) (hFeq n)
    change (c n : ℂ) • ((s n : ℂ) • F n) = (c n : ℂ) • (T (F n) + h) at heq
    rw [smul_add, smul_comm (c n : ℂ) (s n : ℂ), ← T.map_smul] at heq
    change (s n : ℂ) • v n = T (v n) + (c n : ℂ) • h at heq
    rw [← heq, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (hspos n).ne',
      Complex.ofReal_one, one_smul]
  obtain ⟨K, hK, himage⟩ := hcompact.image_closedBall_subset_compact 1
  obtain ⟨y, -, ψ, hψ, hylim⟩ := hK.tendsto_subseq (x := fun n => T (v n))
    (fun n => himage ⟨v n, by simp [hvnorm], rfl⟩)
  let u := ((r⁻¹ : ℝ) : ℂ) • y
  have hψtop := hψ.tendsto_atTop
  have hvlim : Tendsto (fun n => v (ψ n)) atTop (𝓝 u) := by
    have hsinv : Tendsto (fun n => (↑((s (ψ n))⁻¹) : ℂ)) atTop (𝓝 ((r⁻¹ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp ((hslim.comp hψtop).inv₀ hr.ne')
    have hc' : Tendsto (fun n => (c (ψ n) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      simpa only [Complex.ofReal_zero, Function.comp_def] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp (hclim.comp hψtop)
    have hlim := hsinv.smul (hylim.add (hc'.smul (tendsto_const_nhds (x := h))))
    simp only [zero_smul, add_zero] at hlim
    exact hlim.congr fun n => (hveq (ψ n)).symm
  have hunorm : ‖u‖ = 1 :=
    tendsto_nhds_unique hvlim.norm (by simpa only [hvnorm] using tendsto_const_nhds)
  have hy : T u = y :=
    tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp hvlim) hylim
  refine ⟨u, hunorm, (isClosed_realPositiveCone μ).mem_of_tendsto hvlim
    (Eventually.of_forall fun n => hvpos (ψ n)), ?_⟩
  rw [hy]
  dsimp only [u]
  rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne',
    Complex.ofReal_one, one_smul]

/-- The exact determinant operator has an almost everywhere strictly positive
unit eigenvector at its real spectral radius throughout the closed interval. -/
theorem continuedCauchyCompoundOp_positiveRightEigenvector {N m b : ℝ} (hk : 0 < k)
    (hN : 0 < N) (hm : 0 < m) (hb : b ∈ Icc (-N) N) :
    let T := continuedCauchyCompoundOp k hN hm hb
    let r := (spectralRadius ℂ T).toReal
    0 < r ∧ ∃ v : Lp ℂ 2 (compoundMeasure k m), ‖v‖ = 1 ∧
      T v = (r : ℂ) • v ∧
      ∀ᵐ X ∂compoundMeasure k m, (v X).im = 0 ∧ 0 < (v X).re := by
  dsimp only
  let T := continuedCauchyCompoundOp k hN hm hb
  let r := (spectralRadius ℂ T).toReal
  have htop : spectralRadius ℂ T ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnnorm T)
  have hr : 0 < r := ENNReal.toReal_pos
    (continuedCauchyCompoundOp_spectralRadius_pos hk hN hm hb).ne' htop
  obtain ⟨z, f, hf, hz, heig⟩ := continuedCauchyCompoundOp_peripheralEigenvector hk hN hm hb
  have hzre : ‖z‖ = r := by
    simpa using congrArg ENNReal.toReal hz
  obtain ⟨g, hg₀, -, hg, hsub⟩ :=
    continuedCauchyCompoundOp_modulus_subinvariant hk hN hm hb hf heig
  rw [hzre] at hsub
  obtain ⟨v, hvnorm, hvpos, hveig⟩ := cone_compact_eigenvector
    (continuedCauchyCompoundOp_isCompact hN hm hb)
    (fun _ hw => continuedCauchyCompoundOp_preservesCone hk hN hm hb hw)
    hg hg₀ hr (ENNReal.ofReal_toReal htop).symm hsub
  refine ⟨hr, v, hvnorm, hveig, ?_⟩
  have hv₀ : v ≠ 0 := by
    intro hzero
    simp [hzero] at hvnorm
  have himprove := continuedCauchyCompoundOp_improvesCone hk hN hm hb hvpos hv₀
  rw [hveig] at himprove
  filter_upwards [hvpos, himprove, Lp.coeFn_smul (r : ℂ) v] with X hX hT heq
  rw [heq, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hT
  exact ⟨hX.1, pos_of_mul_pos_right hT.2 hr.le⟩

/-- The adjoint has the same radius, since each power is the adjoint of
the corresponding power of the original operator and has the same norm. -/
private theorem compound_adjoint_spectralRadius {N m b : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) :
    spectralRadius ℂ (continuedCauchyCompoundOp k hN hm hb).adjoint =
      spectralRadius ℂ (continuedCauchyCompoundOp k hN hm hb) := by
  let T := continuedCauchyCompoundOp k hN hm hb
  apply tendsto_nhds_unique (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T.adjoint)
  simpa only [← ContinuousLinearMap.star_eq_adjoint, ← star_pow, norm_star] using
    spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T

/-- The exact determinant operator and its Hilbert-space adjoint have
almost everywhere strictly positive unit eigenvectors at the same positive
real radius, including both endpoints of the signed parameter interval. -/
theorem continuedCauchyCompoundOp_positivePerronPair {N m b : ℝ} (hk : 0 < k)
    (hN : 0 < N) (hm : 0 < m) (hb : b ∈ Icc (-N) N) :
    let T := continuedCauchyCompoundOp k hN hm hb
    let r := (spectralRadius ℂ T).toReal
    0 < r ∧ ∃ u v : Lp ℂ 2 (compoundMeasure k m),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ T u = (r : ℂ) • u ∧ T.adjoint v = (r : ℂ) • v ∧
      (∀ᵐ X ∂compoundMeasure k m, (u X).im = 0 ∧ 0 < (u X).re) ∧
      (∀ᵐ X ∂compoundMeasure k m, (v X).im = 0 ∧ 0 < (v X).re) := by
  dsimp only
  obtain ⟨hr, u, hunorm, hueig, hupos⟩ :=
    continuedCauchyCompoundOp_positiveRightEigenvector hk hN hm hb
  have hleft := continuedCauchyCompoundOp_positiveRightEigenvector hk hN hm
    (show -b ∈ Icc (-N) N from ⟨by linarith [hb.2], by linarith [hb.1]⟩)
  dsimp only at hleft
  rw [← continuedCauchyCompoundOp_adjoint hN hm hb, compound_adjoint_spectralRadius hN hm hb]
    at hleft
  obtain ⟨-, v, hvnorm, hveig, hvpos⟩ := hleft
  exact ⟨hr, u, v, hunorm, hvnorm, hueig, hveig, hupos, hvpos⟩

private theorem integral_strictMono_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [(ae μ).NeBot] {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, f x < g x) :
    (∫ x, f x ∂μ) < ∫ x, g x ∂μ := by
  have hle : f ≤ᵐ[μ] g := h.mono fun _ hx => hx.le
  refine lt_of_le_of_ne (integral_mono_ae hf hg hle) fun heq => ?_
  obtain ⟨x, hlt, hx⟩ := (h.and ((integral_eq_iff_of_ae_le hf hg hle).mp heq)).exists
  exact hlt.ne hx

private theorem weightedPerronInput_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u₀ u₁ : Lp ℂ 2 μ} {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (had : a + d = 1)
    (hu₀ : ∀ᵐ X ∂μ, 0 < (u₀ X).re) (hu₁ : ∀ᵐ X ∂μ, 0 < (u₁ X).re) :
    MemLp (fun X => (((u₀ X).re ^ a * (u₁ X).re ^ d : ℝ) : ℂ)) 2 μ := by
  have hm₀ := (Lp.memLp u₀).re
  have hm₁ := (Lp.memLp u₁).re
  have hmeas := ((Real.continuous_rpow_const ha.le).comp_aestronglyMeasurable
      hm₀.aestronglyMeasurable).mul
    ((Real.continuous_rpow_const hd.le).comp_aestronglyMeasurable hm₁.aestronglyMeasurable)
  apply MemLp.ofReal
  apply ((hm₀.const_mul a).add (hm₁.const_mul d)).of_le hmeas
  filter_upwards [hu₀, hu₁] with X h₀ h₁
  change ‖(u₀ X).re ^ a * (u₁ X).re ^ d‖ ≤ ‖a * (u₀ X).re + d * (u₁ X).re‖
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h₀.le _) (Real.rpow_nonneg h₁.le _)),
    Real.norm_of_nonneg (add_nonneg (mul_nonneg ha.le h₀.le) (mul_nonneg hd.le h₁.le))]
  exact Real.geom_mean_le_arith_mean2_weighted ha.le hd.le h₀.le h₁.le had

private theorem compoundOp_re_integral {N m b : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) (f : Lp ℂ 2 (compoundMeasure k m)) :
    ∀ᵐ U ∂compoundMeasure k m,
      Integrable (fun X => continuedCauchyCompound N b U X * (f X).re) (compoundMeasure k m) ∧
      (continuedCauchyCompoundOp k hN hm hb f U).re =
        ∫ X, continuedCauchyCompound N b U X * (f X).re ∂compoundMeasure k m := by
  filter_upwards [continuedCauchyCompoundOp_ae hN hm hb f, compound_row_integrable hN hm hb f]
    with U heq hint
  refine ⟨?_, ?_⟩
  · simpa only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using hint.re
  · rw [heq, ← RCLike.re_to_complex, ← integral_re hint]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]

private theorem compoundOp_normalized_row {N m b r : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) {u : Lp ℂ 2 (compoundMeasure k m)}
    (hr : 0 < r) (heig : continuedCauchyCompoundOp k hN hm hb u = (r : ℂ) • u)
    (hu : ∀ᵐ X ∂compoundMeasure k m, 0 < (u X).re) :
    ∀ᵐ U ∂compoundMeasure k m,
      let P := fun X => (continuedCauchyCompound N b U X * (u X).re) / (r * (u U).re)
      Integrable P (compoundMeasure k m) ∧ ∫ X, P X ∂compoundMeasure k m = 1 := by
  have hrow := compoundOp_re_integral hN hm hb u
  rw [heig] at hrow
  filter_upwards [hrow, hu, Lp.coeFn_smul (r : ℂ) u] with U ⟨hint, heq⟩ hU hsmul
  have hmean : (∫ X, continuedCauchyCompound N b U X * (u X).re ∂compoundMeasure k m) =
      r * (u U).re := by
    rw [← heq, hsmul, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  exact ⟨hint.div_const _, by rw [integral_div, hmean, div_self (mul_pos hr hU).ne']⟩

private theorem weighted_square_sub {a d b₀ b₁ : ℝ} (had : a + d = 1) :
    (a * b₀ + d * b₁)^2 - a * b₀^2 - d * b₁^2 = -(a * d * (b₁ - b₀)^2) := by
  rw [show d = 1 - a by linarith]
  ring

private theorem weightedKernel_lt {N m b₀ b₁ a d : ℝ} (hk : 0 < k)
    (hN : 0 < N) (hm : 0 < m) (hb₀ : b₀ ∈ Icc (-N) N) (hb₁ : b₁ ∈ Icc (-N) N)
    (hne : b₀ ≠ b₁) (ha : 0 < a) (hd : 0 < d) (had : a + d = 1)
    {U X : Fin k → ℝ} (hU : U ∈ orderedChamber m) (hX : X ∈ orderedChamber m) :
    continuedCauchyCompound N (a * b₀ + d * b₁) U X <
      Real.exp (-(curvatureFloor k N m / 2) * (a * d * (b₁ - b₀)^2)) *
        (continuedCauchyCompound N b₀ U X ^ a * continuedCauchyCompound N b₁ U X ^ d) := by
  have hb := convex_Icc (-N) N hb₀ hb₁ ha.le hd.le had
  have h₀ := continuedCauchyCompound_pos hk hN hm hb₀ hU hX
  have h₁ := continuedCauchyCompound_pos hk hN hm hb₁ hU hX
  have hmid : 0 < continuedCauchyCompound N (a * b₀ + d * b₁) U X :=
    continuedCauchyCompound_pos hk hN hm hb hU hX
  have h := (continuedCauchyCompound_strictConvexOn hk hN hm hU hX).2 hb₀ hb₁ hne ha hd had
  simp only [smul_eq_mul] at h
  have hlog : Real.log (continuedCauchyCompound N (a * b₀ + d * b₁) U X) <
      -(curvatureFloor k N m / 2) * (a * d * (b₁ - b₀)^2) +
        (Real.log (continuedCauchyCompound N b₀ U X) * a +
          Real.log (continuedCauchyCompound N b₁ U X) * d) := by
    linarith only [h, congrArg (fun x => (curvatureFloor k N m / 2) * x)
      (weighted_square_sub (b₀ := b₀) (b₁ := b₁) had)]
  simpa only [Real.exp_add, Real.exp_log hmid, ← Real.rpow_def_of_pos h₀,
    ← Real.rpow_def_of_pos h₁] using Real.exp_lt_exp.mpr hlog

private theorem weighted_row_lt {α : Type*} [MeasurableSpace α] {μ : Measure α} [(ae μ).NeBot]
    {F F₀ F₁ : α → ℝ} {a d q c₀ c₁ : ℝ}
    (ha : 0 < a) (hd : 0 < d) (had : a + d = 1) (hq : 0 < q)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hF : Integrable F μ) (h₀ : Integrable F₀ μ) (h₁ : Integrable F₁ μ)
    (hm₀ : ∫ X, F₀ X ∂μ = 1) (hm₁ : ∫ X, F₁ X ∂μ = 1)
    (hpoint : ∀ᵐ X ∂μ, 0 < F₀ X ∧ 0 < F₁ X ∧
      F X < q * ((c₀ * F₀ X) ^ a * (c₁ * F₁ X) ^ d)) :
    (∫ X, F X ∂μ) < q * (c₀ ^ a * c₁ ^ d) := by
  let c := q * (c₀ ^ a * c₁ ^ d)
  have hc : 0 < c := mul_pos hq (mul_pos (Real.rpow_pos_of_pos hc₀ _) (Real.rpow_pos_of_pos hc₁ _))
  have hG : Integrable (fun X => a * F₀ X + d * F₁ X) μ :=
    (h₀.const_mul a).add (h₁.const_mul d)
  have hlt : (∫ X, F X ∂μ) < ∫ X, c * (a * F₀ X + d * F₁ X) ∂μ := by
    apply integral_strictMono_ae hF (hG.const_mul c)
    filter_upwards [hpoint] with X ⟨hx₀, hx₁, hlt⟩
    refine hlt.trans_le ?_
    rw [Real.mul_rpow hc₀.le hx₀.le, Real.mul_rpow hc₁.le hx₁.le]
    calc
      _ = c * (F₀ X ^ a * F₁ X ^ d) := by dsimp [c]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.geom_mean_le_arith_mean2_weighted ha.le hd.le hx₀.le hx₁.le had) hc.le
  rwa [integral_const_mul, integral_add (h₀.const_mul a) (h₁.const_mul d),
    integral_const_mul, integral_const_mul, hm₀, hm₁, mul_one, mul_one, had, mul_one] at hlt

private theorem adjoint_eigenvalue_lt_of_ae_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [(ae μ).NeBot] {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {v ℓ : Lp ℂ 2 μ} {r c : ℝ}
    (heig : T.adjoint ℓ = (r : ℂ) • ℓ)
    (hℓ : ∀ᵐ X ∂μ, (ℓ X).im = 0 ∧ 0 < (ℓ X).re)
    (hv : ∀ᵐ X ∂μ, 0 < (v X).re)
    (hsub : ∀ᵐ X ∂μ, (T v X).re < c * (v X).re) :
    r < c := by
  have hpair (w : Lp ℂ 2 μ) :
      Integrable (fun X => (w X).re * (ℓ X).re) μ ∧
      (⟪ℓ, w⟫_ℂ).re = ∫ X, (w X).re * (ℓ X).re ∂μ := by
    have hint := L2.integrable_inner (𝕜 := ℂ) ℓ w
    have heq : (fun X => (⟪ℓ X, w X⟫_ℂ).re) =ᵐ[μ] fun X => (w X).re * (ℓ X).re := by
      filter_upwards [hℓ] with X hX
      simp [RCLike.inner_apply, Complex.mul_re, hX.1]
    refine ⟨(integrable_congr heq).mp hint.re, ?_⟩
    rw [L2.inner_def, ← RCLike.re_to_complex, ← integral_re hint]
    exact integral_congr_ae heq
  obtain ⟨hint, hval⟩ := hpair v
  obtain ⟨hintT, hvalT⟩ := hpair (T v)
  have hpos : 0 < ∫ X, (v X).re * (ℓ X).re ∂μ := by
    simpa using (integral_strictMono_ae (integrable_zero α ℝ μ) hint
      ((hv.and hℓ).mono fun _ h => mul_pos h.1 h.2.2))
  have hlt : (∫ X, (T v X).re * (ℓ X).re ∂μ) < ∫ X, c * ((v X).re * (ℓ X).re) ∂μ := by
    apply integral_strictMono_ae hintT (hint.const_mul c)
    filter_upwards [hsub, hℓ] with X hX hℓX
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right hX hℓX.2
  rw [integral_const_mul, ← hvalT, ← T.adjoint_inner_left, heig, inner_smul_left,
    Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, hval] at hlt
  exact lt_of_mul_lt_mul_right hlt hpos.le

private theorem compound_spectral_chord {N m b₀ b₁ a d : ℝ} (hk : 0 < k)
    (hN : 0 < N) (hm : 0 < m) (hb₀ : b₀ ∈ Icc (-N) N) (hb₁ : b₁ ∈ Icc (-N) N)
    (hb : a * b₀ + d * b₁ ∈ Icc (-N) N) (hne : b₀ ≠ b₁)
    (ha : 0 < a) (hd : 0 < d) (had : a + d = 1) :
    let r₀ := (spectralRadius ℂ (continuedCauchyCompoundOp k hN hm hb₀)).toReal
    let r₁ := (spectralRadius ℂ (continuedCauchyCompoundOp k hN hm hb₁)).toReal
    let r := (spectralRadius ℂ (continuedCauchyCompoundOp k hN hm hb)).toReal
    0 < r₀ ∧ 0 < r₁ ∧ 0 < r ∧ r <
      Real.exp (-(curvatureFloor k N m / 2) * (a * d * (b₁ - b₀)^2)) * (r₀ ^ a * r₁ ^ d) := by
  intro r₀ r₁ r
  obtain ⟨hr₀, u₀, -, heig₀, hu₀⟩ := continuedCauchyCompoundOp_positiveRightEigenvector hk hN hm hb₀
  obtain ⟨hr₁, u₁, -, heig₁, hu₁⟩ := continuedCauchyCompoundOp_positiveRightEigenvector hk hN hm hb₁
  obtain ⟨hr, -, ℓ, -, -, -, heig, -, hℓ⟩ := continuedCauchyCompoundOp_positivePerronPair hk hN hm hb
  refine ⟨hr₀, hr₁, hr, ?_⟩
  let μ := compoundMeasure k m
  have : (ae μ).NeBot := ae_neBot.mpr fun hzero => by
    have hpos := chamber_measure_pos (k := k) hm
    change 0 < μ (orderedChamber m) at hpos
    simp [hzero] at hpos
  let w := fun X : Fin k → ℝ => (u₀ X).re ^ a * (u₁ X).re ^ d
  have hwLp : MemLp (fun X => (w X : ℂ)) 2 μ :=
    weightedPerronInput_memLp ha hd had (hu₀.mono fun _ h => h.2) (hu₁.mono fun _ h => h.2)
  let v := hwLp.toLp (fun X => (w X : ℂ))
  have hvrep : ∀ᵐ X ∂μ, (v X).re = w X :=
    hwLp.coeFn_toLp.mono fun X h => by exact congrArg Complex.re h
  have hvpos : ∀ᵐ X ∂μ, 0 < (v X).re := by
    filter_upwards [hvrep, hu₀, hu₁] with X hX hx₀ hx₁
    rw [hX]
    exact mul_pos (Real.rpow_pos_of_pos hx₀.2 _) (Real.rpow_pos_of_pos hx₁.2 _)
  apply adjoint_eigenvalue_lt_of_ae_lt heig hℓ hvpos
  let q := Real.exp (-(curvatureFloor k N m / 2) * (a * d * (b₁ - b₀)^2))
  filter_upwards [compoundOp_re_integral hN hm hb v,
    compoundOp_normalized_row hN hm hb₀ hr₀ heig₀ (hu₀.mono fun _ h => h.2),
    compoundOp_normalized_row hN hm hb₁ hr₁ heig₁ (hu₁.mono fun _ h => h.2),
    hu₀, hu₁, hvrep, chamber_ae (k := k) m]
    with U ⟨hint, hrow⟩ ⟨hint₀, hmean₀⟩ ⟨hint₁, hmean₁⟩ hU₀ hU₁ hrep hU
  let c₀ := r₀ * (u₀ U).re
  let c₁ := r₁ * (u₁ U).re
  have hc₀ : 0 < c₀ := mul_pos hr₀ hU₀.2
  have hc₁ : 0 < c₁ := mul_pos hr₁ hU₁.2
  have hbound := weighted_row_lt (q := q) ha hd had (Real.exp_pos _) hc₀ hc₁ hint
    hint₀ hint₁ hmean₀ hmean₁
  rw [hrow]
  have hscale : q * (c₀ ^ a * c₁ ^ d) = (q * (r₀ ^ a * r₁ ^ d)) * (v U).re := by
    rw [hrep]
    dsimp only [c₀, c₁, w]
    rw [Real.mul_rpow hr₀.le hU₀.2.le, Real.mul_rpow hr₁.le hU₁.2.le]
    ring
  rw [← hscale]
  apply hbound
  filter_upwards [hu₀, hu₁, hvrep, chamber_ae (k := k) m] with X hx₀ hx₁ hXrep hX
  have hK₀ := continuedCauchyCompound_pos hk hN hm hb₀ hU hX
  have hK₁ := continuedCauchyCompound_pos hk hN hm hb₁ hU hX
  refine ⟨div_pos (mul_pos hK₀ hx₀.2) hc₀, div_pos (mul_pos hK₁ hx₁.2) hc₁, ?_⟩
  rw [hXrep]
  have cancel (x c : ℝ) (hc : 0 < c) : c * (x / c) = x := by
    rw [mul_comm, div_mul_cancel₀ _ hc.ne']
  rw [cancel _ _ hc₀, cancel _ _ hc₁, Real.mul_rpow hK₀.le hx₀.2.le,
    Real.mul_rpow hK₁.le hx₁.2.le]
  calc
    _ < (q * (continuedCauchyCompound N b₀ U X ^ a *
          continuedCauchyCompound N b₁ U X ^ d)) * w X :=
      mul_lt_mul_of_pos_right (weightedKernel_lt hk hN hm hb₀ hb₁ hne ha hd had hU hX)
        (mul_pos (Real.rpow_pos_of_pos hx₀.2 _) (Real.rpow_pos_of_pos hx₁.2 _))
    _ = _ := by dsimp [w]; ring

/-- Log of the exact real spectral radius with the kernel curvature quadratic
subtracted. The function is extended by zero off the signed interval. -/
def adjustedCompoundLogRadius (k : ℕ) {N m : ℝ} (hN : 0 < N) (hm : 0 < m) (b : ℝ) : ℝ :=
  if hb : b ∈ Icc (-N) N then
    Real.log (spectralRadius ℂ (continuedCauchyCompoundOp k hN hm hb)).toReal -
      curvatureFloor k N m / 2 * b ^ 2
  else 0

/-- The exact determinant spectral radius has strict logarithmic chords at
the kernel curvature floor throughout the closed signed parameter interval. -/
theorem continuedCauchyCompoundOp_strictConvexOn_logSpectralRadius {N m : ℝ} (hk : 0 < k)
    (hN : 0 < N) (hm : 0 < m) :
    StrictConvexOn ℝ (Icc (-N) N) (adjustedCompoundLogRadius k hN hm) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro b₀ hb₀ b₁ hb₁ hne a d ha hd had
  simp only [smul_eq_mul]
  have hb : a * b₀ + d * b₁ ∈ Icc (-N) N := convex_Icc (-N) N hb₀ hb₁ ha.le hd.le had
  simp only [adjustedCompoundLogRadius, dite_eq_left hb₀, dite_eq_left hb₁, dite_eq_left hb]
  obtain ⟨hr₀, hr₁, hr, hlt⟩ := compound_spectral_chord hk hN hm hb₀ hb₁ hb hne ha hd had
  have hr₀pow := Real.rpow_pos_of_pos hr₀ a
  have hr₁pow := Real.rpow_pos_of_pos hr₁ d
  have hlog := Real.log_lt_log hr hlt
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos hr₀pow hr₁pow).ne',
    Real.log_exp, Real.log_mul hr₀pow.ne' hr₁pow.ne', Real.log_rpow hr₀,
    Real.log_rpow hr₁] at hlog
  linarith only [hlog, congrArg (fun x => (curvatureFloor k N m / 2) * x)
      (weighted_square_sub (b₀ := b₀) (b₁ := b₁) had)]

end

end D5.S3.Analytic.Fourier.CauchyCompoundOperator
