/- GID: D5/S3/Analytic/Fourier/CauchyInputProjection
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyInputProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A common polynomial input projection for Cauchy kernel restrictions. -/

import D5.S3.Quantum.Analysis.Wigner.IntegralKernelGram
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Polynomial input projection for the rational Cauchy kernel -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set NullConeGravity HilbertSchmidt
open D5.S3.Quantum.Analysis.NullConeGravity.QuarterPowerSqrtHilbertSchmidt (hsSq)
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace D5.S3.Analytic.Fourier.CauchyInputProjection

abbrev Input := Lp ℂ 2 (volume : Measure ℝ)

private def denominator (a u v : ℝ) : ℂ := (a : ℂ) - Complex.I * ((u - v : ℝ) : ℂ)

private theorem le_denominator_norm (a u v : ℝ) : |a| ≤ ‖denominator a u v‖ := by
  simpa [denominator, Complex.mul_re, Complex.sub_re] using
    Complex.abs_re_le_norm (denominator a u v)

private def cauchy (a u v : ℝ) : ℂ :=
  ((2 * (Real.pi : ℂ)) * denominator a u v)⁻¹

/-- The Cauchy kernel extended by zero from the chosen output and input sets. -/
def restrictedKernel (a : ℝ) (input output : Set ℝ) (p : ℝ × ℝ) : ℂ :=
  (output ×ˢ input).indicator (fun p => cauchy a p.1 p.2) p

private def monomial (cell : Set ℝ) (center : ℝ) (degree : ℕ) : ℝ → ℂ :=
  cell.indicator (fun v => ((v - center : ℝ) : ℂ) ^ degree)

private theorem monomial_memLp {a c : ℝ} {cell : Set ℝ} (hm : MeasurableSet cell)
    (hw : ∀ v ∈ cell, |v - c| ≤ a / 2) (k : ℕ) :
    MemLp (monomial cell c k) 2 volume := by
  have hsub : cell ⊆ Icc (c - a / 2) (c + a / 2) := by
    intro v hv
    have ⟨hl, hr⟩ := abs_le.mp (hw v hv)
    exact ⟨by linarith, by linarith⟩
  let : IsFiniteMeasure (volume.restrict cell) :=
    ⟨by simpa [Measure.restrict_apply_univ] using
      (measure_mono hsub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)⟩
  rw [monomial, memLp_indicator_iff_restrict hm.nullMeasurableSet]
  refine MemLp.of_bound (by fun_prop) ((a / 2) ^ k) ?_
  filter_upwards [ae_restrict_mem hm] with v hv
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hw v hv) _

private def basisMonomial {n m : ℕ} {a : ℝ} (cell : Fin n → Set ℝ) (center : Fin n → ℝ)
    (hmeas : ∀ j, MeasurableSet (cell j))
    (hwidth : ∀ j v, v ∈ cell j → |v - center j| ≤ a / 2) (i : Fin n × Fin m) : Input :=
  (monomial_memLp (hmeas i.1) (hwidth i.1) i.2).toLp (monomial (cell i.1) (center i.1) i.2)

/-- The span of the m monomials on each input cell, extended by zero. -/
def polynomialSpace {n : ℕ} (m : ℕ) {a : ℝ} (cell : Fin n → Set ℝ) (center : Fin n → ℝ)
    (hmeas : ∀ j, MeasurableSet (cell j))
    (hwidth : ∀ j v, v ∈ cell j → |v - center j| ≤ a / 2) : Submodule ℂ Input :=
  Submodule.span ℂ (range (basisMonomial (m := m) cell center hmeas hwidth))

instance {n m : ℕ} {a : ℝ} {cell : Fin n → Set ℝ} {center : Fin n → ℝ}
    {hmeas : ∀ j, MeasurableSet (cell j)}
    {hwidth : ∀ j v, v ∈ cell j → |v - center j| ≤ a / 2} :
    FiniteDimensional ℂ (polynomialSpace m cell center hmeas hwidth) :=
  FiniteDimensional.span_of_finite ℂ (finite_range _)

private def ratioCoeff (a u c : ℝ) : ℂ := -Complex.I / denominator a u c

private theorem cell_error {a u v c : ℝ} (ha : 0 < a) (hv : |v - c| ≤ a / 2) (m : ℕ) :
    ‖cauchy a u v - ∑ k : Fin m, cauchy a u c *
        ratioCoeff a u c ^ (k : ℕ) * ((v - c : ℝ) : ℂ) ^ (k : ℕ)‖ ≤
      (1 / 2 : ℝ) ^ m * ‖cauchy a u v‖ := by
  have hden (t : ℝ) : a ≤ ‖denominator a u t‖ := by
    simpa [abs_of_pos ha] using le_denominator_norm a u t
  have hd (t : ℝ) : denominator a u t ≠ 0 :=
    norm_pos_iff.mp (ha.trans_le (hden t))
  let q := ratioCoeff a u c * ((v - c : ℝ) : ℂ)
  have hq : ‖q‖ ≤ 1 / 2 := by
    rw [show q = (-Complex.I * ((v - c : ℝ) : ℂ)) / denominator a u c by
      unfold q ratioCoeff; ring, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    apply (div_le_iff₀ (ha.trans_le (hden c))).2
    linarith [hden c]
  have hfactor : denominator a u c * (1 - q) = denominator a u v := by
    unfold q ratioCoeff
    field_simp [hd c]
    push_cast
    unfold denominator
    push_cast
    ring
  have hkernel : cauchy a u c = cauchy a u v * (1 - q) := by
    unfold cauchy
    rw [← hfactor]
    field_simp [hd c, hd v, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
      show 1 - q ≠ 0 from fun h => hd v (by rw [← hfactor, h, mul_zero])]
  have hpoly :
      (∑ k : Fin m, cauchy a u c *
        ratioCoeff a u c ^ (k : ℕ) * ((v - c : ℝ) : ℂ) ^ (k : ℕ)) =
        cauchy a u c * ∑ k ∈ Finset.range m, q ^ k := by
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun k => cauchy a u c * ratioCoeff a u c ^ k * ((v - c : ℝ) : ℂ) ^ k)]
    apply Finset.sum_congr rfl
    intro k _
    rw [show q ^ k = ratioCoeff a u c ^ k * ((v - c : ℝ) : ℂ) ^ k from mul_pow _ _ _,
      mul_assoc]
  rw [hpoly, hkernel, mul_assoc, mul_comm (1 - q), geom_sum_mul_neg,
    show cauchy a u v - cauchy a u v * (1 - q ^ m) = cauchy a u v * q ^ m by ring,
    norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hq _) (norm_nonneg _)

private theorem row_error {n m : ℕ} {a : ℝ} (ha : 0 < a)
    (cell : Fin n → Set ℝ) (center : Fin n → ℝ)
    (hmeas : ∀ j, MeasurableSet (cell j))
    (hwidth : ∀ j v, v ∈ cell j → |v - center j| ≤ a / 2)
    {input output : Set ℝ}
    (hcover : ∀ᵐ v ∂(volume : Measure ℝ), v ∈ input ↔ ∃ j, v ∈ cell j)
    (hdisjoint : ∀ᵐ v ∂(volume : Measure ℝ), ∀ j k, v ∈ cell j → v ∈ cell k → j = k)
    (u : ℝ) (hrow : MemLp (fun v => restrictedKernel a input output (u, v)) 2 volume) :
    let U := polynomialSpace m cell center hmeas hwidth
    let r := hrow.star.toLp (star (fun v => restrictedKernel a input output (u, v)))
    ‖r - U.starProjection r‖ ≤ (1 / 2 : ℝ) ^ m * ‖r‖ := by
  classical
  let U := polynomialSpace m cell center hmeas hwidth
  let r := hrow.star.toLp (star (fun v => restrictedKernel a input output (u, v)))
  let coeff (i : Fin n × Fin m) :=
    if u ∈ output then conj (cauchy a u (center i.1) * ratioCoeff a u (center i.1) ^ (i.2 : ℕ))
    else 0
  let g (i : Fin n × Fin m) := basisMonomial cell center hmeas hwidth i
  let p : Input := ∑ i, coeff i • g i
  have hp : p ∈ U :=
    Submodule.sum_mem U fun i _ => U.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have hp_ae : ∀ᵐ v ∂(volume : Measure ℝ),
      p v = ∑ i, coeff i * monomial (cell i.1) (center i.1) i.2 v := by
    have he (i : Fin n × Fin m) : ∀ᵐ v ∂(volume : Measure ℝ),
        (coeff i • g i : Input) v = coeff i * monomial (cell i.1) (center i.1) i.2 v := by
      filter_upwards [Lp.coeFn_smul (coeff i) (g i),
        (monomial_memLp (hmeas i.1) (hwidth i.1) i.2).coeFn_toLp] with v hs hg
      simpa only [Pi.smul_apply, smul_eq_mul, show g i v = _ from hg] using hs
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => coeff i • g i),
      ae_all_iff.mpr he] with v hs he
    simpa only [Finset.sum_apply, he] using hs
  let scale : ℂ := ((1 / 2 : ℝ) ^ m : ℝ)
  have herr : ‖r - p‖ ≤ ‖scale • r‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub r p, Lp.coeFn_smul scale r, hrow.star.coeFn_toLp,
      hp_ae, hcover, hdisjoint] with v hsub hs hr hpv hcov hdis
    change r v = conj (restrictedKernel a input output (u, v)) at hr
    rw [hsub, hs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hr, hpv, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ m)]
    have hz (h : v ∉ input) (j : Fin n) : v ∉ cell j := fun hj => h (hcov.mpr ⟨j, hj⟩)
    by_cases hu : u ∈ output
    · by_cases hv : v ∈ input
      · obtain ⟨j, hj⟩ := hcov.mp hv
        rw [Fintype.sum_prod_type]
        have hsum :
            (∑ x : Fin n, ∑ y : Fin m, coeff (x, y) * monomial (cell x) (center x) y v) =
            ∑ y : Fin m, coeff (j, y) * monomial (cell j) (center j) y v := by
          apply Finset.sum_eq_single j
          · intro x _ hx
            have hnot : v ∉ cell x := fun he => hx (hdis x j he hj)
            simp [monomial, hnot]
          · simp
        rw [hsum]
        simp only [restrictedKernel, indicator_of_mem (show (u, v) ∈ output ×ˢ input from
          ⟨hu, hv⟩), coeff, ite_eq_left hu, monomial, indicator_of_mem hj]
        have hconj :
            (∑ k : Fin m, conj (cauchy a u (center j) * ratioCoeff a u (center j) ^ (k : ℕ)) *
              ((v - center j : ℝ) : ℂ) ^ (k : ℕ)) =
            conj (∑ k : Fin m, cauchy a u (center j) * ratioCoeff a u (center j) ^ (k : ℕ) *
              ((v - center j : ℝ) : ℂ) ^ (k : ℕ)) := by
          simp only [_root_.map_sum, map_mul, map_pow, Complex.conj_ofReal]
        rw [hconj, ← map_sub, Complex.norm_conj, Complex.norm_conj]
        exact cell_error ha (hwidth j v hj) m
      · simp [restrictedKernel, hv, monomial, hz hv]
    · simp [restrictedKernel, coeff, hu]
  change ‖r - U.starProjection r‖ ≤ _
  rw [norm_smul, show ‖scale‖ = (1 / 2 : ℝ) ^ m by
    dsimp [scale]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]] at herr
  exact (by
    rw [← dist_eq_norm, U.dist_starProjection_eq_infDist, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hp : ‖r - U.starProjection r‖ ≤ ‖r - p‖).trans herr

private theorem residual_le {U : Submodule ℂ Input} [U.HasOrthogonalProjection]
    (K : ℝ × ℝ → ℂ) (hK : MemLp K 2 (volume.prod volume))
    (c : ℝ)
    (happrox : ∀ u (h : MemLp (fun v => K (u, v)) 2 volume),
      let r := h.star.toLp (star (fun v => K (u, v)))
      ‖r - U.starProjection r‖ ≤ c * ‖r‖) :
    hsSq (integralKernelOp volume K hK * (1 - U.starProjection))
        (isHilbertSchmidt_mul_right (integralKernelOp_hilbertSchmidt volume K hK)) ≤
      c ^ 2 * hsSq (integralKernelOp volume K hK)
        (integralKernelOp_hilbertSchmidt volume K hK) := by
  classical
  let w := (exists_hilbertBasis ℂ Input).choose
  let b : HilbertBasis w ℂ Input := (exists_hilbertBasis ℂ Input).choose_spec.choose
  have hb : ⇑b = ((↑) : w → Input) := (exists_hilbertBasis ℂ Input).choose_spec.choose_spec
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology Input := Lp.SecondCountableTopology
  have hs : w.Countable := by
    apply (HereditarilyLindelofSpace.isLindelof w).countable_of_isDiscrete
    refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx =>
      ⟨Metric.ball x 1, Metric.isOpen_ball, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_singleton_iff]
    refine ⟨fun ⟨hyball, hy⟩ => ?_, fun h => h.symm ▸ ⟨Metric.mem_ball_self one_pos, hx⟩⟩
    by_contra hyx
    have hxy : x ≠ y := Ne.symm hyx
    have hor := b.orthonormal
    rw [hb] at hor
    have hi : ⟪x, y⟫_ℂ = 0 := hor.2 (show (⟨x, hx⟩ : w) ≠ ⟨y, hy⟩ from
      fun h => hxy (congrArg Subtype.val h))
    have hnx : ‖x‖ = 1 := hor.1 ⟨x, hx⟩
    have hny : ‖y‖ = 1 := hor.1 ⟨y, hy⟩
    have he : ‖x - y‖ ^ 2 = 2 := by rw [norm_sub_sq (𝕜 := ℂ), hi, hnx, hny]; norm_num
    have hlt : ‖x - y‖ < 1 := by
      simpa only [Metric.mem_ball, dist_comm y x, dist_eq_norm] using hyball
    nlinarith [norm_nonneg (x - y)]
  let : Countable w := hs.to_subtype
  let A := integralKernelOp volume K hK
  let R : Input →L[ℂ] Input := 1 - U.starProjection
  change (∑' i, ‖(A * R) (b i)‖ ^ 2) ≤ c ^ 2 * ∑' i, ‖A (b i)‖ ^ 2
  rw [integralKernelOp_basis_sq volume b K hK]
  apply Real.tsum_le_of_sum_le (fun _ => sq_nonneg _)
  intro s
  let f (i : w) := A (R (b i))
  have hf (i : w) : Integrable (fun x => ‖f i x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (f i))).mp (Lp.memLp (f i))
  have he : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i ∈ s,
      f i x = KernelSections.kernelEval volume K (R (b i)) x :=
    s.eventually_all.mpr fun i _ => integralKernelOp_ae volume K hK (R (b i))
  calc
    _ = ∫ x, ∑ i ∈ s, ‖f i x‖ ^ 2 := by
      rw [integral_finsetSum s (fun i _ => hf i)]
      exact Finset.sum_congr rfl fun i _ => KernelSections.lp_norm_sq_integral volume (f i)
    _ ≤ ∫ x, c ^ 2 * ∫ y, ‖K (x, y)‖ ^ 2 := by
      apply integral_mono_ae (integrable_finsetSum s (fun i _ => hf i))
        ((KernelSections.kernel_mass_integrable volume hK).const_mul _)
      filter_upwards [he, KernelSections.kernel_section_memLp volume hK] with x hx hrow
      let r := hrow.star.toLp (star (fun v => K (x, v)))
      calc
        _ = ∑ i ∈ s, ‖⟪b i, R r⟫_ℂ‖ ^ 2 := Finset.sum_congr rfl fun i hi => by
          rw [hx i hi, KernelSections.kernelEval, ← KernelSections.section_inner volume hrow, norm_inner_symm]
          congr 2
          change ⟪b i - U.starProjection (b i), r⟫_ℂ = ⟪b i, r - U.starProjection r⟫_ℂ
          rw [inner_sub_left, inner_sub_right, U.inner_starProjection_left_eq_right]
        _ ≤ ‖R r‖ ^ 2 := b.orthonormal.sum_inner_products_le _
        _ ≤ (c * ‖r‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (happrox x hrow) _
        _ = _ := by rw [mul_pow, KernelSections.section_norm volume hrow]
    _ = _ := by
      rw [integral_const_mul, ← integral_prod _ (KernelSections.kernel_sq_integrable volume hK)]

/-- The cell-polynomial orthogonal projection has the stated rank and gives a relative
squared Hilbert–Schmidt residual for every square-integrable output restriction. -/
theorem cauchy_input_projection {n : ℕ} (m : ℕ) {a : ℝ} (ha : 0 < a)
    (lo hi : ℝ) (cell : Fin n → Set ℝ) (center : Fin n → ℝ)
    (hmeas : ∀ j, MeasurableSet (cell j))
    (hwidth : ∀ j v, v ∈ cell j → |v - center j| ≤ a / 2)
    (hcover : ∀ᵐ v ∂(volume : Measure ℝ), v ∈ Icc lo hi ↔ ∃ j, v ∈ cell j)
    (hdisjoint : ∀ᵐ v ∂(volume : Measure ℝ), ∀ j k, v ∈ cell j → v ∈ cell k → j = k) :
    let U := polynomialSpace m cell center hmeas hwidth
    let J := U.starProjection
    Cardinal.toNat (LinearMap.rank J.toLinearMap) ≤ m * n ∧
    ∀ (output : Set ℝ), MeasurableSet output →
      ∀ (hK : MemLp (restrictedKernel a (Icc lo hi) output) 2 (volume.prod volume)),
      let L := integralKernelOp volume _ hK
      let hL : IsHilbertSchmidt L := integralKernelOp_hilbertSchmidt volume _ hK
      let hR : IsHilbertSchmidt (L * (1 - J)) := isHilbertSchmidt_mul_right hL
      hsSq (L * (1 - J)) hR ≤ (1 / 4 : ℝ) ^ m * hsSq L hL := by
  dsimp only
  constructor
  · change Module.finrank ℂ ↥(polynomialSpace m cell center hmeas hwidth).starProjection.range
      ≤ m * n
    rw [Submodule.range_starProjection]
    change Set.finrank ℂ (range (basisMonomial (m := m) cell center hmeas hwidth)) ≤ m * n
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using
      (finrank_range_le_card (R := ℂ) (basisMonomial (m := m) cell center hmeas hwidth))
  · intro output _ hK
    have he := residual_le _ hK ((1 / 2 : ℝ) ^ m)
      (row_error (m := m) ha cell center hmeas hwidth hcover hdisjoint)
    rwa [← pow_mul, Nat.mul_comm, pow_mul, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at he

end D5.S3.Analytic.Fourier.CauchyInputProjection
