import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-! The Mellin transform and centered tail of the exponential Mangoldt sum. -/

open MeasureTheory Set
open scoped ENNReal

namespace ExponentialMangoldtMellinDraft

noncomputable section

/-- The uncentered prime-power sum. The coefficient at zero vanishes. -/
def exponentialMangoldt (x : ℝ) : ℝ :=
  ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / x)

private def coefficient (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ)

private theorem coefficient_zero : coefficient 0 = 0 := by
  simp [coefficient]

private def laplaceTerm (n : ℕ) (t : ℝ) : ℂ :=
  coefficient n * (Real.exp (-(n : ℝ) * t) : ℂ)

private def laplace (t : ℝ) : ℂ :=
  ∑' n : ℕ, laplaceTerm n t

private theorem laplaceTerm_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => laplaceTerm n t) := by
  apply Summable.of_norm_bounded (Real.summable_pow_mul_exp_neg_nat_mul 1 ht)
  intro n
  have hΛ : ArithmeticFunction.vonMangoldt n ≤ (n : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg n))
  calc
    ‖laplaceTerm n t‖ = ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) * t) := by
      simp only [laplaceTerm, coefficient, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
    _ ≤ (n : ℝ) * Real.exp (-(n : ℝ) * t) :=
      mul_le_mul_of_nonneg_right hΛ (Real.exp_nonneg _)
    _ = (n : ℝ) ^ (1 : ℕ) * Real.exp (-t * n) := by
      simp only [pow_one, neg_mul, mul_comm (n : ℝ) t]

private theorem dirichletNorm_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖coefficient n‖ / (n : ℝ) ^ s.re) := by
  have h : LSeriesSummable coefficient s := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  refine h.norm.congr fun n => ?_
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst n
    simp [coefficient_zero]
  · rfl

private theorem laplace_inv (x : ℝ) :
    laplace x⁻¹ = (exponentialMangoldt x : ℂ) := by
  simp only [laplace, laplaceTerm, coefficient, exponentialMangoldt,
    Complex.ofReal_tsum, Complex.ofReal_mul, div_eq_mul_inv]

private theorem mellin_laplace {s : ℂ} (hs : 1 < s.re) :
    mellin laplace s = Complex.Gamma s * LSeries coefficient s := by
  -- Mathlib evaluates the one-exponential integral and sums the integrals of norms.
  have h := hasSum_mellin
    (a := coefficient) (p := fun n : ℕ => (n : ℝ)) (F := laplace) (s := s)
    (fun n => by
      rcases eq_or_ne n 0 with rfl | hn
      · exact Or.inl coefficient_zero
      · exact Or.inr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
    (lt_trans zero_lt_one hs)
    (fun t ht => (laplaceTerm_summable (Set.mem_Ioi.mp ht)).hasSum)
    (dirichletNorm_summable hs)
  have h' : HasSum (fun n : ℕ => Complex.Gamma s * LSeries.term coefficient s n)
      (mellin laplace s) := by
    refine h.congr_fun fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [coefficient_zero]
    · simp only [LSeries.term_of_ne_zero hn, mul_div_assoc, Complex.ofReal_natCast]
  calc
    mellin laplace s = ∑' n : ℕ, Complex.Gamma s * LSeries.term coefficient s n :=
      h'.tsum_eq.symm
    _ = Complex.Gamma s * LSeries coefficient s := by rw [LSeries, tsum_mul_left]

/-- The actual uncentered exponential Mangoldt transform on its half-plane of
absolute convergence. The substitution is the reciprocal Mellin change of variables. -/
theorem exponentialMangoldt_mellin {s : ℂ} (hs : 1 < s.re) :
    (∫ x : ℝ in Ioi 0, (x : ℂ) ^ (-s - 1) * (exponentialMangoldt x : ℂ)) =
      -Complex.Gamma s * deriv riemannZeta s / riemannZeta s := by
  have hz : LSeries coefficient s = -deriv riemannZeta s / riemannZeta s :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  calc
    _ = mellin (fun x => laplace x⁻¹) (-s) := by
      simp only [mellin, smul_eq_mul, laplace_inv]
    _ = mellin laplace s := by rw [mellin_comp_inv, neg_neg]
    _ = _ := by rw [mellin_laplace hs, hz, ← mul_div_assoc, mul_neg, neg_mul]

private def weightedTerm (s : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (s - 1) * laplaceTerm n t

private theorem weightedTerm_integrable {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    IntegrableOn (weightedTerm s n) (Ioi 0) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hz : weightedTerm s 0 = fun _ : ℝ => (0 : ℂ) := by
      funext t
      unfold weightedTerm laplaceTerm
      rw [coefficient_zero, zero_mul, mul_zero]
    simpa only [hz] using
      (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℂ)) (Ioi 0))
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hg : MellinConvergent (fun t : ℝ => (Real.exp (-t) : ℂ)) s := by
    simpa only [MellinConvergent, smul_eq_mul, mul_comm] using
      Complex.GammaIntegral_convergent hs
  have h := (MellinConvergent.comp_mul_left (a := (n : ℝ)) hp).2 hg
  have hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) *
      (Real.exp (-((n : ℝ) * t)) : ℂ)) (Ioi 0) := by
    simpa only [MellinConvergent, smul_eq_mul] using h
  have hmul : IntegrableOn (fun t : ℝ => coefficient n *
      ((t : ℂ) ^ (s - 1) * (Real.exp (-((n : ℝ) * t)) : ℂ))) (Ioi 0) :=
    hi.const_mul (coefficient n)
  refine hmul.congr_fun (fun t _ => ?_) measurableSet_Ioi
  change coefficient n * ((t : ℂ) ^ (s - 1) * (Real.exp (-((n : ℝ) * t)) : ℂ)) =
    (t : ℂ) ^ (s - 1) * (coefficient n * (Real.exp (-(n : ℝ) * t) : ℂ))
  rw [← neg_mul]
  exact mul_left_comm _ _ _

private theorem integral_norm_weightedTerm {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    (∫ t : ℝ in Ioi 0, ‖weightedTerm s n t‖) =
      Real.Gamma s.re * (‖coefficient n‖ / (n : ℝ) ^ s.re) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [weightedTerm, laplaceTerm, coefficient_zero]
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  calc
    _ = ∫ t : ℝ in Ioi 0, ‖coefficient n‖ *
          (t ^ (s.re - 1) * Real.exp (-((n : ℝ) * t))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change ‖(t : ℂ) ^ (s - 1) * (coefficient n * (Real.exp (-(n : ℝ) * t) : ℂ))‖ = _
      rw [mul_left_comm ((t : ℂ) ^ (s - 1)),
        norm_mul, norm_mul, Complex.norm_real (Real.exp _), Real.norm_of_nonneg (Real.exp_nonneg _),
        Complex.norm_cpow_eq_rpow_re_of_pos (Set.mem_Ioi.mp ht), Complex.sub_re,
        Complex.one_re, neg_mul]
    _ = _ := by
      rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hs hp,
        one_div, Real.inv_rpow hp.le, div_eq_mul_inv]
      ring

private theorem mellinConvergent_laplace {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent laplace s := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hi (n : ℕ) : Integrable (weightedTerm s n) μ :=
    weightedTerm_integrable (lt_trans zero_lt_one hs) n
  have hnorm : Summable (fun n : ℕ => ∫ t, ‖weightedTerm s n t‖ ∂μ) := by
    simpa only [μ, integral_norm_weightedTerm (lt_trans zero_lt_one hs)] using
      (dirichletNorm_summable hs).mul_left (Real.Gamma s.re)
  have hintegrable : Integrable (fun t => ∑' n : ℕ, weightedTerm s n t) μ := by
    refine ⟨AEStronglyMeasurable.tsum (fun n => (hi n).1), hasFiniteIntegral_iff_enorm.mpr ?_⟩
    calc
      _ ≤ ∫⁻ t, ∑' n : ℕ, ‖weightedTerm s n t‖ₑ ∂μ := by
        exact lintegral_mono (fun t => enorm_tsum_le_tsum_enorm (f := fun n => weightedTerm s n t))
      _ = ∑' n : ℕ, ENNReal.ofReal (∫ t, ‖weightedTerm s n t‖ ∂μ) := by
        rw [lintegral_tsum (fun n => (hi n).1.enorm)]
        exact tsum_congr (fun n => (ofReal_integral_norm_eq_lintegral_enorm (hi n)).symm)
      _ < ∞ := hnorm.tsum_ofReal_lt_top
  simpa only [MellinConvergent, IntegrableOn, μ, weightedTerm, tsum_mul_left, laplace,
    smul_eq_mul] using hintegrable

/-- The uncentered integral on the positive real axis is absolutely convergent. -/
theorem exponentialMangoldt_mellin_integrable {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1) * (exponentialMangoldt x : ℂ)) (Ioi 0) := by
  have h := (MellinConvergent.comp_rpow (f := laplace) (s := -s)
    (a := (-1 : ℝ)) (by norm_num)).2
  have h' : MellinConvergent laplace (-s / ((-1 : ℝ) : ℂ)) := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, div_neg, div_one, neg_neg] using
      mellinConvergent_laplace hs
  simpa only [MellinConvergent, smul_eq_mul, Real.rpow_neg_one, laplace_inv] using h h'

/-- The exact centered tail above the first dyadic endpoint. -/
theorem exponentialMangoldt_centered_tail {s : ℂ} (hs : 1 < s.re) :
    (∫ x : ℝ in Ioi 2, (x : ℂ) ^ (-s - 1) * ((exponentialMangoldt x : ℂ) - x)) =
      -Complex.Gamma s * deriv riemannZeta s / riemannZeta s -
        (∫ x : ℝ in Ioc 0 2, (x : ℂ) ^ (-s - 1) * (exponentialMangoldt x : ℂ)) -
        (2 : ℂ) ^ (1 - s) / (s - 1) := by
  have hleft := (exponentialMangoldt_mellin_integrable hs).mono_set
    (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 2 ⊆ Ioi 0)
  have hright := (exponentialMangoldt_mellin_integrable hs).mono_set
    (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2))
  have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hleft hright
  rw [Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2),
    exponentialMangoldt_mellin hs] at hsplit
  have hre : (-s).re < -1 := by simpa only [Complex.neg_re, neg_lt_neg_iff] using hs
  have hp : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s)) (Ioi 2) :=
    integrableOn_Ioi_cpow_of_lt hre (by norm_num)
  have hcenter : (∫ x : ℝ in Ioi 2, (x : ℂ) ^ (-s)) =
      (2 : ℂ) ^ (1 - s) / (s - 1) := by
    rw [integral_Ioi_cpow_of_lt hre (by norm_num : (0 : ℝ) < 2)]
    simp only [Complex.ofReal_ofNat, show -s + 1 = 1 - s by ring,
      show (1 : ℂ) - s = -(s - 1) by ring, div_neg, neg_div, neg_neg]
  calc
    _ = ∫ x : ℝ in Ioi 2,
        (x : ℂ) ^ (-s - 1) * (exponentialMangoldt x : ℂ) - (x : ℂ) ^ (-s) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx₀ : (x : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (lt_trans (by norm_num : (0 : ℝ) < 2) (Set.mem_Ioi.mp hx)).ne'
      have hpow : (x : ℂ) ^ (-s - 1) * (x : ℂ) = (x : ℂ) ^ (-s) := calc
        _ = (x : ℂ) ^ (-s - 1) * (x : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]
        _ = _ := by rw [← Complex.cpow_add _ _ hx₀, sub_add_cancel]
      change (x : ℂ) ^ (-s - 1) * ((exponentialMangoldt x : ℂ) - (x : ℂ)) =
        (x : ℂ) ^ (-s - 1) * (exponentialMangoldt x : ℂ) - (x : ℂ) ^ (-s)
      rw [mul_sub, hpow]
    _ = _ := by
      rw [integral_sub hright hp, hcenter, hsplit]
      ring

end

end ExponentialMangoldtMellinDraft
