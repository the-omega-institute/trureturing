/- GID: D5/S3/Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Two Poisson energy identities for the actual shifted xi quotient. -/

import D5.S3.Analytic.ShiftedXiPoisson.HalfPlanePoissonEnergy
import D5.S3.Weil.Scattering.FiniteScatteringCascade
import D5.S3.Zeros.Symmetry.ZetaConjugationCovariance
import D5.S3.Zeros.Resolvent.XiSquareExteriorRemainder
import D5.S3.Zeros.ActualZeroGeometry
import D5.S3.Zeros.GRH
import D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData
import D5.S3.Weil.ZetaBridge.ConvolutionSquareCriticalLine

/-! Poisson energy for the shifted completed-zeta quotient and its zero product. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy

noncomputable section

open Complex Filter
open ProbabilityTheory MeasureTheory
open D5.S3.Analytic.ShiftedXiPoisson.HalfPlanePoissonEnergy
open D5.S3.Weil.Scattering.FiniteScatteringCascade
open D5.S3.Zeros.Symmetry.ZetaConjugationCovariance
open scoped ComplexConjugate
open D5.S3.Zeros.CompletedZeta
open D5.S3.Zeros.ActualZeroGeometry
open D5.S3.Zeros.Resolvent.XiSquareExteriorRemainder
open D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData
open D5.S3.Weil.ZetaBridge.ConvolutionSquareCriticalLine

private abbrev centeredXi (w : ℂ) := xiReading ((1 / 2 : ℂ) + I * w)

private theorem denominator_ne_zero (ε : ℝ) (z : ℂ) (hz : -ε < z.im) :
    centeredXi (z + ε * I) ≠ 0 := by
  have hpos : 0 < (z + ε * I).im := by
    simpa [Complex.add_im, Complex.mul_im] using (show 0 < z.im + ε by linarith)
  exact fun hzero => (ne_of_gt hpos)
    (rh_iff_xi_central_zeros_real.mp riemannHypothesis _ hzero)

private theorem normalized_xi_hasProd (w : ℂ) :
    HasProd (fun k : repeatedIndex zetaZeroData => 1 - w ^ 2 * squareReciprocal zetaZeroData k)
      (centeredXi w / centeredXi 0) := by
  have h := xi_square_source_entire_and_composition.2 w
  simp only [centeredXi, mul_zero, add_zero]
  rw [← h, actual_xi_square_complete_product zetaZeroData]
  exact (square_product_locally_uniform zetaZeroData).hasProd (Set.mem_univ _)

private theorem shifted_quotient_hasProd (ε : ℝ) (z : ℂ) (hz : -ε < z.im) :
    HasProd (fun k : repeatedIndex zetaZeroData =>
      (1 - (z - ε * I) ^ 2 * squareReciprocal zetaZeroData k) /
        (1 - (z + ε * I) ^ 2 * squareReciprocal zetaZeroData k))
      (centeredXi (z - ε * I) / centeredXi (z + ε * I)) := by
  have hn := denominator_ne_zero ε z hz
  have hc : centeredXi 0 ≠ 0 := by
    simpa [centeredXi] using xi_center_nonzero
  have hp := (normalized_xi_hasProd (z - ε * I)).div₀
    (normalized_xi_hasProd (z + ε * I)) (div_ne_zero hn hc)
  convert hp using 1
  field_simp

private theorem norm_hasProd_lt_one {ι : Type*} {f : ι → ℂ} {a : ℂ}
    (hp : HasProd f a) (hle : ∀ i, ‖f i‖ ≤ 1) (k : ι) (hk : ‖f k‖ < 1) : ‖a‖ < 1 := by
  classical
  have hbound : ‖a‖ ≤ ‖f k‖ := by
    apply le_of_tendsto hp.norm
    filter_upwards [Ici_mem_atTop ({k} : Finset ι)] with s hs
    simpa using Finset.prod_le_prod_of_subset_of_le_one₀
      (f := fun i => ‖f i‖) hs (fun i _ => norm_nonneg _) (fun i _ _ => hle i)
  exact hbound.trans_lt hk

private theorem shifted_distance_lt (γ ε : ℝ) (z : ℂ) (he : 0 < ε) (hz : 0 < z.im) :
    ‖z - ε * I - (γ : ℂ)‖ < ‖z + ε * I - (γ : ℂ)‖ := by
  by_contra! h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
    Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] at hsq
  nlinarith [mul_pos he hz]

private theorem paired_factor_lt (γ ε : ℝ) (z : ℂ)
    (hγ : γ ≠ 0) (he : 0 < ε) (hz : 0 < z.im) :
    ‖(1 - (z - ε * I) ^ 2 * ((γ : ℂ) ^ 2)⁻¹) /
      (1 - (z + ε * I) ^ 2 * ((γ : ℂ) ^ 2)⁻¹)‖ < 1 := by
  have h₁ := shifted_distance_lt γ ε z he hz
  have h₂ := shifted_distance_lt (-γ) ε z he hz
  simp only [Complex.ofReal_neg, sub_neg_eq_add] at h₂
  have h₃ := (norm_nonneg _).trans_lt h₁
  have h₄ := (norm_nonneg _).trans_lt h₂
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have hfactor (w : ℂ) :
      1 - w ^ 2 * ((γ : ℂ) ^ 2)⁻¹ =
        ((w - (γ : ℂ)) * (w + (γ : ℂ))) / (-(γ : ℂ) ^ 2) := by
    field_simp
    ring
  rw [hfactor, hfactor, div_div_div_cancel_right₀ (neg_ne_zero.mpr (pow_ne_zero 2 hγc)),
    norm_div, norm_mul, norm_mul, div_lt_one (mul_pos h₃ h₄)]
  calc
    _ ≤ ‖z + ε * I - (γ : ℂ)‖ * ‖z - ε * I + (γ : ℂ)‖ :=
      mul_le_mul_of_nonneg_right h₁.le (norm_nonneg _)
    _ < _ := mul_lt_mul_of_pos_left h₂ h₃

private theorem shifted_quotient_norm_lt_one (ε : ℝ) (z : ℂ) (he : 0 < ε) (hz : 0 < z.im) :
    ‖centeredXi (z - ε * I) / centeredXi (z + ε * I)‖ < 1 := by
  have hp := shifted_quotient_hasProd ε z (by linarith)
  have hstrict (k : repeatedIndex zetaZeroData) (hk : 0 < (zetaZeroData.gamma k.1).re) :
      ‖(1 - (z - ε * I) ^ 2 * squareReciprocal zetaZeroData k) /
        (1 - (z + ε * I) ^ 2 * squareReciprocal zetaZeroData k)‖ < 1 := by
    have hγ := (gamma_im_eq_zero_iff_zero_on_critical_line zetaZeroData k.1).mpr
      (rh_iff_nontrivial_zeros_on_line.mp riemannHypothesis _
        (zetaZeroData_isNontrivial k.1))
    have hcast : zetaZeroData.gamma k.1 = ((zetaZeroData.gamma k.1).re : ℂ) := by
      apply Complex.ext <;> simp [hγ]
    unfold squareReciprocal
    rw [ite_eq_left hk, hcast]
    exact paired_factor_lt _ _ _ (ne_of_gt hk) he hz
  have hle (k : repeatedIndex zetaZeroData) :
      ‖(1 - (z - ε * I) ^ 2 * squareReciprocal zetaZeroData k) /
        (1 - (z + ε * I) ^ 2 * squareReciprocal zetaZeroData k)‖ ≤ 1 := by
    by_cases hk : 0 < (zetaZeroData.gamma k.1).re
    · exact (hstrict k hk).le
    · simp [squareReciprocal, hk]
  have hexists : ∃ n, 0 < (zetaZeroData.gamma n).re := by
    rcases lt_or_gt_of_ne (gamma_real_nonzero zetaZeroData 0) with hn | hn
    · exact ⟨zetaZeroData.reflection 0, by simpa using (neg_pos.mpr hn)⟩
    · exact ⟨0, hn⟩
  obtain ⟨n, hn⟩ := hexists
  let k : repeatedIndex zetaZeroData := ⟨n, ⟨0, zetaZeroData_multiplicity_pos n⟩⟩
  exact norm_hasProd_lt_one hp hle k (hstrict k hn)

private def signedFactor (ε t γ : ℝ) : ℝ :=
  (t - γ) ^ 2 / ((t - γ) ^ 2 + 4 * ε ^ 2)

private theorem signedFactor_nonneg (ε t γ : ℝ) : 0 ≤ signedFactor ε t γ := by
  unfold signedFactor
  positivity

private theorem signedFactor_le_one (ε t γ : ℝ) (he : 0 < ε) :
    signedFactor ε t γ ≤ 1 := by
  have hden : 0 < (t - γ) ^ 2 + 4 * ε ^ 2 := by positivity
  exact (div_le_one hden).mpr (by nlinarith [sq_nonneg ε])

private theorem multipliable_of_unit_interval {ι : Type*} {f : ι → ℝ}
    (h₀ : ∀ k, 0 ≤ f k) (h₁ : ∀ k, f k ≤ 1) : Multipliable f := by
  refine ⟨⨅ s : Finset ι, ∏ k ∈ s, f k, ?_⟩
  exact tendsto_atTop_ciInf (Finset.prod_anti_set_of_le_one₀ h₀ h₁)
    ⟨0, fun _ ⟨s, hs⟩ => hs ▸ Finset.prod_nonneg (fun k _ => h₀ k)⟩

private theorem paired_factor_norm_sq (ε t γ : ℝ) (hγ : γ ≠ 0) :
    ‖(1 - ((t : ℂ) + ε * I - ε * I) ^ 2 * ((γ : ℂ) ^ 2)⁻¹) /
      (1 - ((t : ℂ) + ε * I + ε * I) ^ 2 * ((γ : ℂ) ^ 2)⁻¹)‖ ^ 2 =
      signedFactor ε t γ * signedFactor ε t (-γ) := by
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have hfactor (w : ℂ) :
      1 - w ^ 2 * ((γ : ℂ) ^ 2)⁻¹ =
        ((w - (γ : ℂ)) * (w + (γ : ℂ))) / (-(γ : ℂ) ^ 2) := by
    field_simp
    ring
  have hratio (q : ℝ) :
      ‖(t : ℂ) - (q : ℂ)‖ ^ 2 /
        ‖(t : ℂ) + ε * I + ε * I - (q : ℂ)‖ ^ 2 = signedFactor ε t q := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp [signedFactor, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
      Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.mul_im]
    congr 1 <;> ring
  rw [add_sub_cancel_right, hfactor, hfactor,
    div_div_div_cancel_right₀ (neg_ne_zero.mpr (pow_ne_zero 2 hγc))]
  simp only [norm_div, norm_mul, div_pow, mul_pow]
  rw [mul_div_mul_comm, hratio γ]
  simpa only [Complex.ofReal_neg, sub_neg_eq_add] using
    congrArg (fun r => signedFactor ε t γ * r) (hratio (-γ))

private theorem shifted_quotient_norm_sq_hasProd (ε t : ℝ) (he : 0 < ε) :
    HasProd (fun k : repeatedIndex zetaZeroData =>
      signedFactor ε t (zetaZeroData.gamma k.1).re)
      (‖centeredXi t / centeredXi ((t : ℂ) + (2 * ε) * I)‖ ^ 2) := by
  let γ (k : repeatedIndex zetaZeroData) := (zetaZeroData.gamma k.1).re
  let f (k : repeatedIndex zetaZeroData) := signedFactor ε t (γ k)
  let positive (k : repeatedIndex zetaZeroData) := if 0 < γ k then f k else 1
  let negative (k : repeatedIndex zetaZeroData) := if 0 < γ k then 1 else f k
  let reflection : Equiv.Perm (repeatedIndex zetaZeroData) :=
    Equiv.sigmaCongr zetaZeroData.reflection
      (fun n => finCongr (zetaZeroData.multiplicity_reflection n).symm)
  have href (k : repeatedIndex zetaZeroData) : γ (reflection k) = -γ k := by
    change (zetaZeroData.gamma (zetaZeroData.reflection k.1)).re = -γ k
    simp [γ]
  have hpos := multipliable_of_unit_interval (f := positive)
    (fun k => by unfold positive; split <;> simp [f, signedFactor_nonneg])
    (fun k => by unfold positive; split <;> simp [f, signedFactor_le_one _ _ _ he])
  have hneg := multipliable_of_unit_interval (f := negative)
    (fun k => by unfold negative; split <;> simp [f, signedFactor_nonneg])
    (fun k => by unfold negative; split <;> simp [f, signedFactor_le_one _ _ _ he])
  have hsigned : HasProd f ((∏' k, positive k) * ∏' k, negative k) :=
    (hpos.hasProd.mul hneg.hasProd).congr_fun (fun k => by
      by_cases hk : 0 < γ k <;> simp [positive, negative, hk])
  have hreindexed := reflection.hasProd_iff.mpr hneg.hasProd
  have hpair := hpos.hasProd.mul hreindexed
  have hcomplex := shifted_quotient_hasProd ε ((t : ℂ) + ε * I) (by
    simp [Complex.add_im, Complex.mul_im]
    linarith)
  have hnorm := hcomplex.norm.mul hcomplex.norm
  have hinf : HasProd (fun k => positive k * (negative ∘ reflection) k)
      (‖centeredXi t / centeredXi ((t : ℂ) + (2 * ε) * I)‖ ^ 2) := by
    have hshift : (t : ℂ) + ε * I + ε * I = (t : ℂ) + (2 * ε) * I := by ring
    rw [← hshift, pow_two, ← add_sub_cancel_right (t : ℂ) ((ε : ℂ) * I)]
    convert hnorm using 1
    · ext k
      rw [← pow_two]
      by_cases hk : 0 < γ k
      · have hnegk : ¬ 0 < γ (reflection k) := by rw [href]; linarith
        simp only [positive, negative, Function.comp_apply, ite_eq_left hk, ite_eq_right hnegk]
        have hg := (gamma_im_eq_zero_iff_zero_on_critical_line zetaZeroData k.1).mpr
          (rh_iff_nontrivial_zeros_on_line.mp riemannHypothesis _ (zetaZeroData_isNontrivial k.1))
        have hc : zetaZeroData.gamma k.1 = (γ k : ℂ) := by
          apply Complex.ext <;> simp [γ, hg]
        unfold squareReciprocal
        rw [ite_eq_left hk, hc, paired_factor_norm_sq ε t (γ k) (ne_of_gt hk)]
        simp only [f, href]
      · have hg : γ k ≠ 0 := gamma_real_nonzero zetaZeroData k.1
        have hposk : 0 < γ (reflection k) := by
          rw [href]
          exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hk) hg)
        simp [positive, negative, Function.comp_apply, squareReciprocal, γ, hk, hposk]
    · simp only [add_sub_cancel_right]
  have heq := hpair.unique hinf
  rwa [heq] at hsigned


private abbrev B (ε : ℝ) (z : ℂ) :=
  centeredXi (z - ε * I) / centeredXi (z + ε * I)

private theorem B_eq_scattering (ε : ℝ) (z : ℂ) :
    B ε z = shiftedXiScattering (ε : ℂ) z := by
  change xiReading ((1 / 2 : ℂ) + I * (z - ε * I)) /
      xiReading ((1 / 2 : ℂ) + I * (z + ε * I)) = _
  rw [shiftedXiScattering,
    ← xi_reading_reflection ((1 / 2 : ℂ) + I * (z - ε * I)),
    ← xi_reading_reflection ((1 / 2 : ℂ) + I * (z + ε * I))]
  congr 2 <;> ring_nf <;> simp [Complex.I_sq, sub_eq_add_neg]

/-- A positive shift of the completed-zeta quotient is strictly contractive
in the open upper half-plane. -/
theorem shifted_xi_scattering_norm_lt_one (ε : ℝ) (z : ℂ) (he : 0 < ε) (hz : 0 < z.im) :
    ‖shiftedXiScattering (ε : ℂ) z‖ < 1 := by
  rw [← B_eq_scattering]
  exact shifted_quotient_norm_lt_one ε z he hz

private theorem B_boundary_norm (ε t : ℝ) (he : 0 < ε) : ‖B ε (t : ℂ)‖ = 1 := by
  have hn := denominator_ne_zero ε (t : ℂ) (by simpa using neg_lt_zero.mpr he)
  have hreflect :
      centeredXi ((t : ℂ) - ε * I) = conj (centeredXi ((t : ℂ) + ε * I)) := by
    change xiReading ((1 / 2 : ℂ) + I * ((t : ℂ) - ε * I)) =
      conj (xiReading ((1 / 2 : ℂ) + I * ((t : ℂ) + ε * I)))
    rw [← xi_reading_one_sub_conj]
    congr 1
    apply Complex.ext <;>
      simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im]
    ring
  change ‖centeredXi ((t : ℂ) - ε * I) / centeredXi ((t : ℂ) + ε * I)‖ = 1
  rw [hreflect, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hn)]

private theorem B_diff (ε : ℝ) :
    DifferentiableOn ℂ (B ε) {z : ℂ | -ε < z.im} := by
  have h (c : ℂ) : Differentiable ℂ (fun z : ℂ => centeredXi (z + c)) :=
    xi_reading_differentiable.comp (by fun_prop)
  have hn : Differentiable ℂ (fun z : ℂ => centeredXi (z - ε * I)) := by
    simpa only [sub_eq_add_neg] using h (-(ε * I))
  exact hn.differentiableOn.div (h (ε * I)).differentiableOn
    (fun z hz => denominator_ne_zero ε z hz)

private theorem B_bound (ε : ℝ) (he : 0 < ε) (z : ℂ) (hz : 0 ≤ z.im) : ‖B ε z‖ ≤ 1 := by
  rcases lt_or_eq_of_le hz with h | h
  · rw [B_eq_scattering]
    exact (shifted_xi_scattering_norm_lt_one ε z he h).le
  · have hcast : z = (z.re : ℂ) := by
      apply Complex.ext <;> simp [← h]
    rw [hcast, B_boundary_norm ε z.re he]

private theorem centered_boundary_energy (ε : ℝ) (he : 0 < ε) (a : NNReal) (ha : 0 < a) :
    (∫ t : ℝ, ‖1 - B ε (t : ℂ)‖ ^ 2 ∂cauchyMeasure 0 a) =
      2 * (1 - (B ε (I * (a : ℝ))).re) := by
  have h := cauchy_poisson_energy a ha (f := B ε)
    ((B_diff ε).mono (fun z hz => by
      have h : 0 < z.im := hz
      change -ε < z.im
      linarith))
    ((B_diff ε).continuousOn.mono (fun z hz => by
      have h : 0 ≤ z.im := hz
      change -ε < z.im
      linarith))
    (B_bound ε he)
  simpa only [B_boundary_norm ε _ he, one_pow, sub_self, integral_zero, sub_zero] using h

private theorem centered_interior_energy (ε : ℝ) (he : 0 < ε) (a : NNReal) (ha : 0 < a) :
    (∫ t : ℝ, ‖1 - B ε ((t : ℂ) + ε * I)‖ ^ 2 ∂cauchyMeasure 0 a) =
      2 * (1 - (B ε (I * (a : ℝ) + ε * I)).re) -
        (∫ t : ℝ, (1 - ∏' k : repeatedIndex zetaZeroData,
          signedFactor ε t (zetaZeroData.gamma k.1).re) ∂cauchyMeasure 0 a) := by
  have him (z : ℂ) : (z + ε * I).im = z.im + ε := by
    simp [Complex.add_im, Complex.mul_im]
  let F (z : ℂ) := B ε (z + ε * I)
  have hdiff : DifferentiableOn ℂ F {z : ℂ | 0 ≤ z.im} := by
    refine (B_diff ε).comp (by fun_prop) ?_
    intro z hz
    change 0 ≤ z.im at hz
    change -ε < (z + ε * I).im
    rw [him]
    linarith
  have h := cauchy_poisson_energy a ha (f := F)
    (hdiff.mono (fun z hz => (show 0 < z.im from hz).le)) hdiff.continuousOn
    (fun z hz => B_bound ε he _ (by
      have h : 0 ≤ z.im := hz
      rw [him]
      linarith))
  have hs (t : ℝ) : ‖F (t : ℂ)‖ ^ 2 = ∏' k : repeatedIndex zetaZeroData,
      signedFactor ε t (zetaZeroData.gamma k.1).re := by
    have hs := (shifted_quotient_norm_sq_hasProd ε t he).tprod_eq.symm
    have hshift : (t : ℂ) + ε * I + ε * I = (t : ℂ) + (2 * ε) * I := by ring
    simpa only [F, B, add_sub_cancel_right, hshift] using hs
  simpa only [hs, F] using h

/-- The actual shifted xi quotient has unit boundary norm, so the Poisson
energy on the real boundary is determined by the value at positive height. -/
theorem shifted_xi_boundary_energy (ε : ℝ) (he : 0 < ε) (a : NNReal) (ha : 0 < a) :
    (∫ t : ℝ, ‖1 - shiftedXiScattering (ε : ℂ) (t : ℂ)‖ ^ 2 ∂cauchyMeasure 0 a) =
      2 * (1 - (shiftedXiScattering (ε : ℂ) (I * (a : ℝ))).re) := by
  simpa only [B_eq_scattering] using centered_boundary_energy ε he a ha

/-- On the line at the shift height, the boundary defect is the product
over the actual signed zero ordinates, with every analytic multiplicity. -/
theorem shifted_xi_interior_energy (ε : ℝ) (he : 0 < ε) (a : NNReal) (ha : 0 < a) :
    (∫ t : ℝ, ‖1 - shiftedXiScattering (ε : ℂ) ((t : ℂ) + ε * I)‖ ^ 2
      ∂cauchyMeasure 0 a) =
      2 * (1 - (shiftedXiScattering (ε : ℂ) (I * (a : ℝ) + ε * I)).re) -
        (∫ t : ℝ, (1 - ∏' k : repeatedIndex zetaZeroData,
          (t - (zetaZeroData.gamma k.1).re) ^ 2 /
            ((t - (zetaZeroData.gamma k.1).re) ^ 2 + 4 * ε ^ 2)) ∂cauchyMeasure 0 a) := by
  simpa only [B_eq_scattering, signedFactor] using centered_interior_energy ε he a ha

#print axioms shifted_xi_scattering_norm_lt_one
#print axioms shifted_xi_boundary_energy
#print axioms shifted_xi_interior_energy

end

end D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy
