/- GID: D5/S3/Analytic/Fourier/CauchyCornerFinitePart
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerFinitePart
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict increase and a finite logarithmic part for the symmetric Cauchy corner. -/

import D5.S3.Analytic.Fourier.CauchyCornerSquareComparison
import D5.S3.Quantum.Analysis.TraceClass.FinitePinching

/-! # The logarithmic finite part of the symmetric Cauchy corner -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter NullConeGravity HilbertSchmidt
open TraceClass TraceClassCompression
open scoped ENNReal ComplexConjugate InnerProductSpace Topology
open D5.S3.Observer.HilbertGeometry.HilbertPathFundamentalTheorem
open D5.S3.Analytic.Fourier.CauchyCornerTrace
open D5.S3.Analytic.Fourier.CauchyCornerTrace.LaplaceFactors
open D5.S3.Analytic.Fourier.CauchyCornerSquareComparison

namespace D5.S3.Analytic.Fourier.CauchyCornerFinitePart

local notation "vol" => (volume : Measure ℝ)
local notation "volPair" => (Measure.prod vol vol)
local notation "Line" => (Lp ℂ 2 vol)

private theorem mixed_trace (U V : ℝ × ℝ → ℂ) (hU : MemLp U 2 volPair)
    (hV : MemLp V 2 volPair) :
    let A := integralKernelOp vol U hU
    let B := integralKernelOp vol V hV
    (trace (star A * B) (isTraceClass_mul_of_isHilbertSchmidt
      (isHilbertSchmidt_star (integralKernelOp_hilbertSchmidt vol U hU))
      (integralKernelOp_hilbertSchmidt vol V hV))).re =
      ∫ p, (conj (U p) * V p).re ∂volPair := by
  classical
  let A := integralKernelOp vol U hU
  let B := integralKernelOp vol V hV
  let hA := integralKernelOp_hilbertSchmidt vol U hU
  let hB := integralKernelOp_hilbertSchmidt vol V hV
  have hAB : IsTraceClass (star A * B) :=
    isTraceClass_mul_of_isHilbertSchmidt (isHilbertSchmidt_star hA) hB
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology Line := Lp.SecondCountableTopology
  obtain ⟨s, b, hb⟩ := exists_hilbertBasis ℂ Line
  let : Countable s :=
    (CountableBasisPort.countable_of_orthonormal
      (hb ▸ b.orthonormal)).to_subtype
  have hsum : integralKernelOp vol (U + V) (hU.add hV) = A + B := by
    let K : Fin 2 → ℝ × ℝ → ℂ := ![U, V]
    have hK (i : Fin 2) : MemLp (K i) 2 volPair := by
      fin_cases i
      · exact hU
      · exact hV
    have he (p : ℝ × ℝ) : (∑ i, (1 : ℂ) * K i p) = (U + V) p := by
      simp [Fin.sum_univ_two, K]
    have hS := (hU.add hV).ae_eq (.of_forall fun p => (he p).symm)
    calc
      _ = integralKernelOp vol _ hS :=
        integralKernelOp_congr_ae vol _ _ (.of_forall fun p => (he p).symm)
      _ = _ := by rw [kernelOp_weighted_sum K hK (fun _ => 1) hS]; simp [Fin.sum_univ_two, K, A, B]
  let D : s → ℝ := fun i => (⟪b i, (star A * B) (b i)⟫_ℂ).re
  have hD : Summable D :=
    Complex.reCLM.summable (summable_trace_diagonal_of_isTraceClass hAB b)
  have hcol (i : s) : ‖(A + B) (b i)‖ ^ 2 = ‖A (b i)‖ ^ 2 + 2 * D i + ‖B (b i)‖ ^ 2 := by
    change ‖A (b i) + B (b i)‖ ^ 2 = _
    rw [norm_add_sq (𝕜 := ℂ)]
    simp [D, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.adjoint_inner_right]
  have hcols := integralKernelOp_basis_sq vol b (U + V) (hU.add hV)
  rw [hsum] at hcols
  simp_rw [hcol] at hcols
  rw [((summable_norm_sq_apply_of_hilbertBasis s b hA).add (hD.mul_left 2)).tsum_add
      (summable_norm_sq_apply_of_hilbertBasis s b hB),
    (summable_norm_sq_apply_of_hilbertBasis s b hA).tsum_add (hD.mul_left 2),
    tsum_mul_left, integralKernelOp_basis_sq, integralKernelOp_basis_sq] at hcols
  have hprod := hU.star.integrable_mul hV
  have hre : Integrable (fun p => (conj (U p) * V p).re) volPair :=
    Complex.reCLM.integrable_comp hprod
  have hscalar (p : ℝ × ℝ) :
      ‖(U + V) p‖ ^ 2 = ‖U p‖ ^ 2 + 2 * (conj (U p) * V p).re + ‖V p‖ ^ 2 := by
    simpa [Complex.inner, mul_comm] using norm_add_sq (𝕜 := ℂ) (U p) (V p)
  simp_rw [hscalar] at hcols
  have hU₂ := KernelSections.kernel_sq_integrable vol hU
  have hV₂ := KernelSections.kernel_sq_integrable vol hV
  have hsum₂ : Integrable (fun p => ‖U p‖ ^ 2 + 2 * (conj (U p) * V p).re) volPair :=
    hU₂.add (hre.const_mul 2)
  rw [integral_add hsum₂ hV₂, integral_add hU₂ (hre.const_mul 2),
    integral_const_mul] at hcols
  change (trace _ hAB).re = _
  rw [trace_eq_of_hilbertBasis hAB b, Complex.re_tsum
    (summable_trace_diagonal_of_isTraceClass hAB b)]
  change (∑' i, D i) = _
  linarith only [hcols]

private def χ (r R : ℝ) : ℝ → ℂ := (Ioo r R).indicator fun _ => 1

private theorem χ_measurable (r R : ℝ) : Measurable (χ r R) :=
  measurable_const.indicator measurableSet_Ioo

private theorem χ_bound (r R x : ℝ) : ‖χ r R x‖ ≤ 1 := by
  by_cases hx : x ∈ Ioo r R <;> simp [χ, hx]

private theorem χ_mem (r R : ℝ) : MemLp (χ r R) ∞ vol :=
  memLp_top_of_bound (χ_measurable r R).aestronglyMeasurable 1 (.of_forall (χ_bound r R))

private def P (r R : ℝ) : Line →L[ℂ] Line := mulOp vol (χ r R) (χ_mem r R)

private theorem P_ae (r R : ℝ) (f : Line) :
    (P r R f : ℝ → ℂ) =ᵐ[vol] fun x => χ r R x * f x := mulOp_ae vol _ _ f

private theorem P_projection (r R : ℝ) : IsStarProjection (P r R) := by
  refine isStarProjection_iff'.2 ⟨?_, ?_⟩
  · ext1 f
    apply Lp.ext
    filter_upwards [P_ae r R (P r R f), P_ae r R f] with x hx hx'
    change P r R (P r R f) x = P r R f x
    rw [hx, hx']
    by_cases h : x ∈ Ioo r R <;> simp [χ, h]
  · rw [ContinuousLinearMap.star_eq_adjoint]
    symm
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
    intro f g
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [P_ae r R g, P_ae r R f] with x hx hx'
    rw [hx, hx']
    by_cases h : x ∈ Ioo r R <;> simp [χ, h]

private theorem P_orthogonal {r R s T : ℝ} (h : Disjoint (Ioo r R) (Ioo s T)) :
    P r R * P s T = 0 := by
  ext1 f
  apply Lp.ext
  filter_upwards [P_ae r R (P s T f), P_ae s T f,
    Lp.coeFn_zero ℂ 2 vol] with x hx hy hz
  change P r R (P s T f) x = (0 : Line) x
  rw [hx, hy, hz]
  by_cases hx' : x ∈ Ioo r R
  · simp [χ, hx', fun hy' => Set.disjoint_left.mp h hx' hy']
  · simp [χ, hx']

/-- The trace-class operator for the square of side `r`, extended by zero on the line. -/
def square (r : ℝ) : TraceClass Line :=
  if hr : 0 ≤ r then
    let h := cauchy_corner_trace 1 r r zero_lt_one hr hr
    ofOperator _ h.choose_spec.choose
  else 0

private theorem square_coe {r : ℝ} (hr : 0 ≤ r)
    (hK : MemLp (cornerKernel 1 r r) 2 volPair) :
    (square r).1 = integralKernelOp vol (cornerKernel 1 r r) hK := by
  rw [square, dite_eq_left hr]
  rfl

/-- The full trace norm minus the positive comparator's logarithmic norm. -/
def finitePart (r : ℝ) : ℝ := ‖square r‖ - 1 / 2 * Real.log (1 + 2 * r)

private def shellDensity (x : ℝ) : ℝ := (Real.sqrt (1 + 4 * x ^ 2))⁻¹

/-- The difference between the phase-corrected Cauchy density and the comparator density. -/
def incrementDensity (x : ℝ) : ℝ := shellDensity x - (1 + 2 * x)⁻¹

private def diagPhase (x : ℝ) : ℂ := denom 1 x x / (‖denom 1 x x‖ : ℂ)

private theorem diag_norm (x : ℝ) : ‖denom 1 x x‖ = Real.sqrt (1 + 4 * x ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply, denom_re]
  have hi : (denom 1 x x).im = -2 * x := by simp [denom, Complex.mul_im]; ring
  rw [hi]
  congr 1
  ring

private theorem diagPhase_norm (x : ℝ) : ‖diagPhase x‖ = 1 := by
  rw [diagPhase, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    div_self (by rw [diag_norm]; positivity)]

private theorem diagPhase_measurable : Measurable diagPhase := by
  have h : Continuous (fun x => denom 1 x x) := by unfold denom; fun_prop
  exact h.measurable.div (Complex.continuous_ofReal.measurable.comp h.norm.measurable)

private theorem diagPhase_mem : MemLp diagPhase ∞ vol :=
  memLp_top_of_bound diagPhase_measurable.aestronglyMeasurable 1
    (.of_forall fun x => (diagPhase_norm x).le)

private theorem phase_mulOp_norm : ‖mulOp vol diagPhase diagPhase_mem‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [mulOp_ae vol diagPhase diagPhase_mem f] with x hx
  rw [hx, norm_mul, diagPhase_norm, one_mul]

private theorem inner_compression {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) :
    compress (P 0 r) (square R) = square r := by
  have hR := hr.trans h
  obtain ⟨hKr, _, _⟩ := cauchy_corner_trace 1 r r zero_lt_one hr hr
  obtain ⟨hKR, _, _⟩ := cauchy_corner_trace 1 R R zero_lt_one hR hR
  apply Subtype.ext
  change P 0 r * (square R).1 * P 0 r = (square r).1
  rw [square_coe hR hKR, square_coe hr hKr]
  change mulOp vol (χ 0 r) _ ∘L integralKernelOp vol _ hKR ∘L mulOp vol (χ 0 r) _ = _
  rw [integralKernelOp_mulOp_both]
  apply integralKernelOp_congr_ae
  refine .of_forall fun p => ?_
  by_cases hx : p.1 ∈ Ioo 0 r <;> by_cases hy : p.2 ∈ Ioo 0 r
  · have hsub : Ioo 0 r ⊆ Ioo 0 R := Ioo_subset_Ioo_right h
    simp [χ, cornerKernel, hx, hy, hsub hx, hsub hy]
  all_goals simp [χ, cornerKernel, hx, hy]

private def weightedIndicator (r R x : ℝ) : ℂ := diagPhase x * χ r R x

private theorem weightedIndicator_mem (r R : ℝ) : MemLp (weightedIndicator r R) ∞ vol :=
  diagPhase_mem.mul (χ_mem r R)

private theorem phase_projection (r R : ℝ) :
    mulOp vol diagPhase diagPhase_mem * P r R =
      mulOp vol (weightedIndicator r R) (weightedIndicator_mem r R) := by
  ext1 f
  apply Lp.ext
  filter_upwards [mulOp_ae vol diagPhase diagPhase_mem (P r R f), P_ae r R f,
    mulOp_ae vol (weightedIndicator r R) (weightedIndicator_mem r R) f] with x hx hp hm
  change mulOp vol diagPhase diagPhase_mem (P r R f) x = _
  rw [hx, hp, hm]
  exact (mul_assoc _ _ _).symm

private def leftFeature (r R : ℝ) (p : ℝ × ℝ) : ℂ :=
  conj (weightedIndicator r R p.2 * feature 1 1 R p)

private def rightFeature (r R : ℝ) (p : ℝ × ℝ) : ℂ :=
  χ r R p.2 * feature rotation 1 R p

private theorem liftMultiplier {m : ℝ → ℂ} (hm : Measurable m) (hb : ∀ x, ‖m x‖ ≤ 1) :
    MemLp (m ∘ Prod.snd) ∞ volPair :=
  memLp_top_of_bound (hm.comp measurable_snd).aestronglyMeasurable 1
    (.of_forall fun p => hb p.2)

private theorem leftFeature_mem (r R : ℝ) : MemLp (leftFeature r R) 2 volPair := by
  have hm : Measurable (weightedIndicator r R) :=
    diagPhase_measurable.mul (χ_measurable r R)
  have hb (x : ℝ) : ‖weightedIndicator r R x‖ ≤ 1 := by
    rw [weightedIndicator, norm_mul, diagPhase_norm, one_mul]
    exact χ_bound r R x
  exact ((liftMultiplier hm hb).mul
    (feature_memLp 1 norm_one (a := 1) (L := R) zero_lt_one) :
    MemLp ((weightedIndicator r R ∘ Prod.snd) * feature 1 1 R) 2 volPair).star

private theorem rightFeature_mem (r R : ℝ) : MemLp (rightFeature r R) 2 volPair :=
  (liftMultiplier (χ_measurable r R) (χ_bound r R)).mul
    (feature_memLp rotation rotation_norm zero_lt_one)

private theorem weighted_shell_operator {r R : ℝ} (hR : 0 ≤ R) :
    mulOp vol diagPhase diagPhase_mem * (compress (P r R) (square R)).1 =
      star (integralKernelOp vol _ (leftFeature_mem r R)) *
        integralKernelOp vol _ (rightFeature_mem r R) := by
  obtain ⟨hK, _, _⟩ := cauchy_corner_trace 1 R R zero_lt_one hR hR
  change mulOp vol diagPhase diagPhase_mem * (P r R * (square R).1 * P r R) = _
  rw [← mul_assoc, ← mul_assoc (mulOp vol diagPhase diagPhase_mem), phase_projection,
    square_coe hR hK, ContinuousLinearMap.star_eq_adjoint, integralKernelOp_adjoint]
  change mulOp vol (weightedIndicator r R) _ ∘L integralKernelOp vol _ hK ∘L
    mulOp vol (χ r R) _ = _
  rw [integralKernelOp_mulOp_both]
  apply integralKernelOp_comp
  refine .of_forall fun p => ?_
  rw [corner_feature 1 R R zero_lt_one p, ← integral_const_mul, ← integral_mul_const]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  simp only [leftFeature, rightFeature, starRingEnd_apply, star_star]
  ring

private theorem phase_diagonal_integral {R x : ℝ} (hx : x ∈ Ioo 0 R) :
    (∫ t, (diagPhase x * (feature 1 1 R (t, x) * feature rotation 1 R (t, x))).re) =
      shellDensity x := by
  have hsec (c : ℂ) (hc : ‖c‖ = 1) :
      MemLp (fun t : ℝ => feature c 1 R (t, x)) 2 vol := by
    refine (memLp_two_iff_integrable_sq_norm ?_).2 ?_
    · exact ((feature_measurable c 1 R).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · simp_rw [feature_sq c hc]
      exact (feature_section 1 R x zero_lt_one).1
  have hprod : Integrable (fun t => feature 1 1 R (t, x) * feature rotation 1 R (t, x)) vol :=
    (hsec 1 norm_one).integrable_mul (hsec rotation rotation_norm)
  have hre : (∫ t, (diagPhase x *
      (feature 1 1 R (t, x) * feature rotation 1 R (t, x))).re) =
      (∫ t, diagPhase x * (feature 1 1 R (t, x) * feature rotation 1 R (t, x))).re :=
    integral_re (hprod.const_mul (diagPhase x))
  rw [hre, integral_const_mul, ← corner_feature 1 R R zero_lt_one (x, x)]
  have hd : denom 1 x x ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [diag_norm]
    positivity
  have hc : (‖denom 1 x x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd)
  rw [cornerKernel, indicator_of_mem (show (x, x) ∈ Ioo 0 R ×ˢ Ioo 0 R from ⟨hx, hx⟩),
    diagPhase, show denom 1 x x / (‖denom 1 x x‖ : ℂ) * (denom 1 x x)⁻¹ =
      (↑(‖denom 1 x x‖⁻¹) : ℂ) by push_cast; field_simp,
    Complex.ofReal_re, diag_norm, shellDensity]

private theorem mixed_feature_integral {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) :
    (∫ p, (conj (leftFeature r R p) * rightFeature r R p).re ∂volPair) =
      ∫ x in r..R, shellDensity x := by
  have hi : Integrable (fun p => conj (leftFeature r R p) * rightFeature r R p) volPair :=
    (leftFeature_mem r R).star.integrable_mul (rightFeature_mem r R)
  have hire : Integrable (fun p => (conj (leftFeature r R p) * rightFeature r R p).re)
      volPair := Complex.reCLM.integrable_comp hi
  rw [integral_prod_symm _ hire]
  have hdiag (x : ℝ) :
      (∫ t, (conj (leftFeature r R (t, x)) * rightFeature r R (t, x)).re) =
        (Ioo r R).indicator shellDensity x := by
    by_cases hx : x ∈ Ioo r R
    · simp only [leftFeature, rightFeature, weightedIndicator, χ, indicator_of_mem hx,
        mul_one, one_mul, starRingEnd_apply, star_star, mul_assoc]
      exact phase_diagonal_integral ⟨hr.trans_lt hx.1, hx.2⟩
    · simp [leftFeature, rightFeature, χ, hx]
  simp_rw [hdiag]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le h]

private theorem pairing_real_of_operator_eq {A B : Line →L[ℂ] Line}
    {S : TraceClass Line} (hB : IsTraceClass B) (h : A * S.1 = B) :
    (tracePairingLinearMap A S).re = (trace B hB).re :=
  congrArg Complex.re ((tracePairingLinearMap_apply A S).trans
    (trace_transport h (isTraceClass_mul_coe A S)))

private theorem phase_pairing (r R : ℝ) (hR : 0 ≤ R) :
    (tracePairingLinearMap (mulOp vol diagPhase diagPhase_mem)
      (compress (P r R) (square R))).re =
        ∫ p, (conj (leftFeature r R p) * rightFeature r R p).re ∂volPair := by
  let hU := leftFeature_mem r R
  let hV := rightFeature_mem r R
  have hB := isTraceClass_mul_of_isHilbertSchmidt
    (isHilbertSchmidt_star (integralKernelOp_hilbertSchmidt vol _ hU))
    (integralKernelOp_hilbertSchmidt vol _ hV)
  exact (pairing_real_of_operator_eq hB (weighted_shell_operator hR)).trans
    (mixed_trace _ _ hU hV)

private theorem shell_bound {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) :
    (∫ x in r..R, shellDensity x) ≤ ‖compress (P r R) (square R)‖ := by
  let S := compress (P r R) (square R)
  let M := mulOp vol diagPhase diagPhase_mem
  calc
    _ = (tracePairingLinearMap M S).re :=
      (phase_pairing r R (hr.trans h)).trans (mixed_feature_integral hr h) |>.symm
    _ ≤ ‖tracePairingLinearMap M S‖ := Complex.re_le_norm _
    _ ≤ ‖M‖ * ‖S‖ := norm_tracePairingLinearMap_apply_le M S
    _ ≤ ‖S‖ := by
      conv_rhs => rw [← one_mul ‖S‖]
      exact mul_le_mul_of_nonneg_right phase_mulOp_norm (norm_nonneg S)

private theorem square_norm_increment {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) :
    (∫ x in r..R, shellDensity x) ≤ ‖square R‖ - ‖square r‖ := by
  let Q : Fin 2 → Line →L[ℂ] Line := ![P 0 r, P r R]
  have hd : Disjoint (Ioo 0 r) (Ioo r R) :=
    Set.disjoint_left.2 fun _ hx hy => (lt_asymm hx.2 hy.1)
  have hQ (i : Fin 2) : IsStarProjection (Q i) := by
    fin_cases i
    · exact P_projection 0 r
    · exact P_projection r R
  have ho (i j : Fin 2) (hne : i ≠ j) : Q i * Q j = 0 := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact P_orthogonal hd
    · exact P_orthogonal hd.symm
    · exact (hne rfl).elim
  have hb := (norm_sum_compress_eq_and_le Q hQ ho (square R)).2
  simp only [Fin.sum_univ_two, Q, Matrix.cons_val_zero, Matrix.cons_val_one] at hb
  rw [inner_compression hr h] at hb
  linarith only [hb, shell_bound hr h]

private theorem finitePart_zero : finitePart 0 = 0 := by
  obtain ⟨hK, hT, hb⟩ := cauchy_corner_trace 1 0 0 zero_lt_one le_rfl le_rfl
  have hn : square 0 = ofOperator _ hT := Subtype.ext (square_coe le_rfl hK)
  have hzero : ‖square 0‖ = 0 := by
    rw [hn, norm_eq_traceNorm]
    exact le_antisymm (by simpa only [ofOperator_coe, mul_zero, zero_div, add_zero,
      Real.log_one, Real.sqrt_zero] using hb) (traceNorm_nonneg _ _)
  simp [finitePart, hzero]

private theorem finitePart_upper {r : ℝ} (hr : 0 ≤ r) : finitePart r ≤ Real.sqrt 2 := by
  obtain ⟨hK, _, hT, _, _, hb⟩ := cauchy_corner_square_comparison 1 r zero_lt_one hr
  have hn : square r = ofOperator _ hT := Subtype.ext (square_coe hr hK)
  rw [finitePart, hn, norm_eq_traceNorm]
  simpa only [div_one, ofOperator_coe] using (le_abs_self _).trans hb

private theorem shellDensity_continuous : Continuous shellDensity := by
  unfold shellDensity
  refine (by fun_prop : Continuous fun x : ℝ => Real.sqrt (1 + 4 * x ^ 2)).inv₀ ?_
  intro x
  positivity

private theorem comparator_continuous {r R : ℝ} (hr : 0 ≤ r) :
    ContinuousOn (fun x : ℝ => (1 + 2 * x)⁻¹) (Icc r R) := by
  refine (by fun_prop : Continuous fun x : ℝ => 1 + 2 * x).continuousOn.inv₀ ?_
  intro x hx
  exact ne_of_gt (by linarith [hr.trans hx.1])

private theorem comparator_integral {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) :
    (∫ x in r..R, (1 + 2 * x)⁻¹) =
      1 / 2 * Real.log (1 + 2 * R) - 1 / 2 * Real.log (1 + 2 * r) := by
  simp_rw [add_comm (1 : ℝ)]
  rw [intervalIntegral.integral_comp_mul_add (fun x : ℝ => x⁻¹) (by norm_num : (2 : ℝ) ≠ 0),
    integral_inv_of_pos (by linarith) (by linarith [hr.trans h]), Real.log_div]
  · simp only [smul_eq_mul, one_div]
    ring
  · linarith [hr.trans h]
  · linarith

private theorem incrementDensity_pos {x : ℝ} (hx : 0 < x) : 0 < incrementDensity x := by
  have h : Real.sqrt (1 + 4 * x ^ 2) < 1 + 2 * x := by
    apply (Real.sqrt_lt' (by positivity)).2
    nlinarith
  exact sub_pos.mpr (inv_lt_inv₀ (by positivity) (by positivity) |>.2 h)

private theorem increment {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) :
    (∫ x in r..R, incrementDensity x) ≤ finitePart R - finitePart r ∧
      (r < R → finitePart r < finitePart R) := by
  have hS := shellDensity_continuous.intervalIntegrable r R (μ := vol)
  have hB := (comparator_continuous (R := R) hr).intervalIntegrable_of_Icc (μ := vol) h
  have hi : IntervalIntegrable incrementDensity vol r R := hS.sub hB
  have hb : (∫ x in r..R, incrementDensity x) ≤ finitePart R - finitePart r := by
    unfold incrementDensity
    rw [intervalIntegral.integral_sub hS hB, comparator_integral hr h]
    unfold finitePart
    linarith only [square_norm_increment hr h]
  refine ⟨hb, fun hn => sub_pos.mp (?_ : 0 < finitePart R - finitePart r)⟩
  exact (intervalIntegral.intervalIntegral_pos_of_pos_on hi
    (fun _ hx => incrementDensity_pos (hr.trans_lt hx.1)) hn).trans_le hb

/-- The centered trace norm starts at zero, increases by at least the integrated density
on each nonnegative interval, and converges to a finite value. -/
theorem cauchy_corner_finite_part :
    finitePart 0 = 0 ∧
      (∀ r R : ℝ, 0 ≤ r → r ≤ R →
        (∫ x in r..R, incrementDensity x) ≤ finitePart R - finitePart r ∧
          (r < R → finitePart r < finitePart R)) ∧
      ∃ d ∈ Icc (0 : ℝ) (Real.sqrt 2), Tendsto finitePart atTop (𝓝 d) := by
  refine ⟨finitePart_zero, fun _ _ hr h => increment hr h, ?_⟩
  let f : Ici (0 : ℝ) → ℝ := fun x => finitePart x
  have hm : Monotone f := by
    intro r R h
    rcases lt_or_eq_of_le h with hl | he
    · exact ((increment r.property h).2 hl).le
    · rw [he]
  have hb : BddAbove (range f) := ⟨Real.sqrt 2, by
    rintro _ ⟨r, rfl⟩
    exact finitePart_upper r.property⟩
  refine ⟨⨆ r, f r, ⟨?_, ciSup_le fun r => finitePart_upper r.property⟩,
    tendsto_comp_val_Ici_atTop.mp (tendsto_atTop_ciSup hm hb)⟩
  calc
    0 = f ⟨0, mem_Ici.2 le_rfl⟩ := finitePart_zero.symm
    _ ≤ ⨆ r, f r := le_ciSup hb _

/-- The centered trace norm converges to a value in the interval with the improved square
comparison as its upper endpoint. -/
theorem cauchy_corner_finite_part_improved :
    ∃ d ∈ Icc (0 : ℝ) (Real.sqrt 2 * (1 - Real.exp (-2) / 2)),
      Tendsto finitePart atTop (𝓝 d) := by
  obtain ⟨d, hd, hlim⟩ := cauchy_corner_finite_part.2.2
  refine ⟨d, ⟨hd.1, le_of_tendsto hlim ?_⟩, hlim⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  obtain ⟨hK, _, hT, _, _, hb, _⟩ :=
    cauchy_corner_square_comparison_improved 1 r zero_lt_one hr
  have hn : square r = ofOperator _ hT := Subtype.ext (square_coe hr hK)
  rw [finitePart, hn, norm_eq_traceNorm]
  simpa only [div_one, ofOperator_coe] using (le_abs_self _).trans hb

end D5.S3.Analytic.Fourier.CauchyCornerFinitePart
