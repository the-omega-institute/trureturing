/- GID: D5/S3/Quantum/Analysis/Hankel/CauchyCellRepeatedNorming
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A balanced nonzero cell operator has no common norming contraction across repeated modulations. -/

import D5.S3.Quantum.Analysis.Hankel.CauchyCellFourierSeparation
import D5.S3.Quantum.Analysis.Hankel.CauchyCellLocalizedTrace
import D5.S3.Quantum.Analysis.TraceClass.TraceNormEquality
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
A nonzero trace-class field with zero localized traces has equal positive and
negative local spectral mass. A common norming contraction across the repeated
modulations would make every positive eigenvector disjoint from every negative
one by Fourier separation. This would force both spectral masses to vanish.
-/

open ContinuousLinearMap MeasureTheory Filter Set Real TraceClass
open D5.S3.Quantum.Analysis.Hankel
open scoped ENNReal InnerProductSpace ComplexOrder

namespace D5.S3.Quantum.Analysis.Hankel.CauchyCell

section
local notation "μ₁" => (volume.restrict (Ioo (0 : ℝ) 1))

private theorem localizeCell_inner_re {s : Set ℝ} (hs : MeasurableSet s) (u : Cell 1) :
    (⟪u, localizeCell s hs u⟫_ℂ).re = ∫ x in s, ‖u x‖ ^ 2 ∂μ₁ := by
  rw [L2.inner_def]
  change Complex.reCLM (∫ x, ⟪u x, (localizeCell s hs u) x⟫_ℂ ∂μ₁) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner u _), ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [localizeCell_ae hs u] with x hx
  rw [hx]
  by_cases h : x ∈ s
  · simp [h, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  · simp [h]

/-- A localized trace is the trace-weighted sum of basis vector masses
on the localization set. -/
private theorem re_trace_localize_eq_eigenvalue_sum {A : TraceClass (Cell 1)}
    {w : Set (Cell 1)} (e : HilbertBasis w ℂ (Cell 1)) (a : w → ℝ)
    (heig : ∀ i, A.1 (e i) = (a i : ℂ) • e i) {s : Set ℝ} (hs : MeasurableSet s) :
    (tracePairing (localizeCell s hs) A).re =
      ∑' i, a i * (∫ x in s, ‖e i x‖ ^ 2 ∂μ₁) := by
  have hsumm := summable_trace_diagonal_of_isTraceClass
    (isTraceClass_mul_coe (localizeCell s hs) A) e
  rw [tracePairing_apply, trace_eq_of_hilbertBasis _ e, Complex.re_tsum hsumm]
  congr 1
  ext i
  rw [mul_apply_eq_comp, heig, map_smul, inner_smul_right]
  simp [Complex.mul_re, localizeCell_inner_re]

end

section

local notation "μ₁" => (volume.restrict (Ioo (0 : ℝ) 1))

private theorem integral_cell_sq_eq (u : Cell 1) :
    (∫ x, ‖u x‖ ^ 2 ∂μ₁) = ‖u‖ ^ 2 := by
  calc
    (∫ x, ‖u x‖ ^ 2 ∂μ₁) =
        Complex.reCLM (∫ x, ⟪u x, u x⟫_ℂ ∂μ₁) := by
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner u u)]
      congr 1
      ext x
      simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    _ = ‖u‖ ^ 2 := by
      rw [← L2.inner_def]
      simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

private theorem setIntegral_cell_sq_le (u : Cell 1) (s : Set ℝ) :
    (∫ x in s, ‖u x‖ ^ 2 ∂μ₁) ≤ ‖u‖ ^ 2 := by
  rw [← integral_cell_sq_eq]
  exact setIntegral_le_integral ((Lp.memLp u).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    (ae_of_all _ fun x => by positivity)

private theorem summable_eigenmass {ι : Type*} (e : ι → Cell 1) (he : ∀ i, ‖e i‖ = 1)
    (a : ι → ℝ) (ha : Summable (fun i => |a i|)) (s : Set ℝ) :
    Summable (fun i => a i * (∫ x in s, ‖e i x‖ ^ 2 ∂μ₁)) := by
  apply Summable.of_norm_bounded ha
  intro i
  have hnonneg : 0 ≤ ∫ x in s, ‖e i x‖ ^ 2 ∂μ₁ := integral_nonneg fun x => sq_nonneg _
  have hle := setIntegral_cell_sq_le (e i) s
  rw [he i, one_pow] at hle
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hle (abs_nonneg (a i))

private theorem aemeasurable_diagonal {ι : Type*} [Countable ι]
    (e : ι → Cell 1) (a : ι → ℝ) :
    AEMeasurable (fun x => ∑' i, ENNReal.ofReal (a i) * ‖e i x‖ₑ ^ 2) μ₁ := by
  apply AEMeasurable.tsum
  intro i
  exact aemeasurable_const.mul ((Lp.aestronglyMeasurable (e i)).enorm.pow_const _)

private theorem lintegral_diagonal {ι : Type*} [Countable ι]
    (e : ι → Cell 1) (he : ∀ i, ‖e i‖ = 1)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hsum : Summable a) (s : Set ℝ) :
    (∫⁻ x in s, ∑' i, ENNReal.ofReal (a i) * ‖e i x‖ₑ ^ 2 ∂μ₁) =
      ENNReal.ofReal (∑' i, a i * (∫ x in s, ‖e i x‖ ^ 2 ∂μ₁)) := by
  have hnonneg (i : ι) : 0 ≤ (∫ x in s, ‖e i x‖ ^ 2 ∂μ₁) :=
    integral_nonneg fun x => sq_nonneg _
  have hsum' : Summable (fun i => |a i|) := by
    simpa only [abs_of_nonneg (ha _)] using hsum
  rw [lintegral_tsum, ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg (ha i) (hnonneg i)) (summable_eigenmass e he a hsum' s)]
  · congr 1
    ext i
    rw [ENNReal.ofReal_mul (ha i), ofReal_integral_eq_lintegral_ofReal
      ((Lp.memLp (e i)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).integrableOn
      (ae_of_all _ fun _ => sq_nonneg _)]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · intro i
    exact aemeasurable_const.mul
      (((Lp.aestronglyMeasurable (e i)).mono_measure Measure.restrict_le_self).enorm.pow_const _)

end

section

local notation "μ₁" => (volume.restrict (Ioo (0 : ℝ) 1))

set_option maxHeartbeats 600000 in
/-- Vanishing localized traces make the positive and negative spectral
diagonal densities agree almost everywhere. -/
private theorem ae_spectral_diagonals_eq_of_localized_trace_zero
    {A : TraceClass (Cell 1)} (hA : IsSelfAdjoint A.1)
    {w : Set (Cell 1)} (e : HilbertBasis w ℂ (Cell 1)) (a : w → ℝ)
    (heig : ∀ i, A.1 (e i) = (a i : ℂ) • e i)
    (hzero : ∀ s (hs : MeasurableSet s), tracePairing (localizeCell s hs) A = 0) :
    (fun x => ∑' i : {i // 0 < a i}, ENNReal.ofReal (a i) * ‖e i x‖ₑ ^ 2) =ᵐ[μ₁]
      (fun x => ∑' i : {i // a i < 0}, ENNReal.ofReal (- a i) * ‖e i x‖ₑ ^ 2) := by
  let P := {i : w | 0 < a i}
  let N := {i : w | a i < 0}
  have hc := countable_nonzero_eigenvalues hA e a heig
  have : Countable P := (hc.mono (fun i (hi : 0 < a i) => hi.ne')).to_subtype
  have : Countable N := (hc.mono (fun i (hi : a i < 0) => hi.ne)).to_subtype
  have ha := summable_abs_eigenvalues hA e a heig
  have hP : Summable (fun i : P => a i) := by
    have h : Summable (fun i : P => |a i|) := ha.comp_injective Subtype.val_injective
    exact h.congr fun i => abs_of_pos i.property
  have hN : Summable (fun i : N => -a i) := by
    have h : Summable (fun i : N => |a i|) := ha.comp_injective Subtype.val_injective
    exact h.congr fun i => abs_of_neg i.property
  change (fun x => ∑' i : P, ENNReal.ofReal (a i) * ‖e i x‖ₑ ^ 2) =ᵐ[μ₁]
    (fun x => ∑' i : N, ENNReal.ofReal (- a i) * ‖e i x‖ₑ ^ 2)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
    (aemeasurable_diagonal (fun i : P => e i) (fun i => a i))
    (aemeasurable_diagonal (fun i : N => e i) (fun i => -a i)) ?_
  intro s hs _
  rw [lintegral_diagonal (fun i : P => e i) (fun i => e.orthonormal.norm_eq_one i)
      _ (fun i => i.property.le) hP,
    lintegral_diagonal (fun i : N => e i) (fun i => e.orthonormal.norm_eq_one i)
      _ (fun i => neg_nonneg.mpr i.property.le) hN]
  congr 1
  let m (i : w) := ∫ x in s, ‖e i x‖ ^ 2 ∂μ₁
  let p (i : w) := max (a i) 0 * m i
  let n (i : w) := max (-a i) 0 * m i
  have hp : Summable p := by
    apply summable_eigenmass e e.orthonormal.norm_eq_one
    apply ha.of_nonneg_of_le
    · exact fun i => abs_nonneg _
    · intro i
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
  have hn : Summable n := by
    apply summable_eigenmass e e.orthonormal.norm_eq_one
    apply ha.of_nonneg_of_le
    · exact fun i => abs_nonneg _
    · intro i
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _)
  have hpSupport : Function.support p ⊆ P := by
    intro i hi
    by_contra! h
    have hi' : a i ≤ 0 := le_of_not_gt h
    exact hi (by simp [p, max_eq_right hi'])
  have hnSupport : Function.support n ⊆ N := by
    intro i hi
    by_contra! h
    have hi' : 0 ≤ a i := le_of_not_gt h
    exact hi (by simp [n, max_eq_right (neg_nonpos.mpr hi')])
  have hpEq : (∑' i : P, a i * m i) = ∑' i, p i := by
    rw [← tsum_subtype_eq_of_support_subset hpSupport]
    exact tsum_congr fun i => by
      have hi : 0 < a i := i.property
      simp only [p, max_eq_left hi.le]
  have hnEq : (∑' i : N, -a i * m i) = ∑' i, n i := by
    rw [← tsum_subtype_eq_of_support_subset hnSupport]
    exact tsum_congr fun i => by
      have hi : a i < 0 := i.property
      simp only [n, max_eq_left (neg_nonneg.mpr hi.le)]
  rw [hpEq, hnEq, ← sub_eq_zero, ← hp.tsum_sub hn]
  have decomposed (i : w) : p i - n i = a i * m i := by
    dsimp [p, n]
    by_cases hi : 0 ≤ a i
    · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), zero_mul, sub_zero]
    · rw [max_eq_right (le_of_not_ge hi), max_eq_left (by linarith : 0 ≤ -a i)]
      ring
  simp_rw [decomposed]
  exact (re_trace_localize_eq_eigenvalue_sum e a heig hs).symm.trans
    (by rw [hzero s hs, Complex.zero_re])

end

section

local notation "μ₁" => (volume.restrict (Ioo (0 : ℝ) 1))

/-- One strictly positive spectral weight forces nonzero diagonal mass. -/
private theorem diagonal_ne_ae_zero {ι : Type*} [Countable ι]
    (e : ι → Cell 1) (he : ∀ i, ‖e i‖ = 1)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hsum : Summable a) (j : ι) (hj : 0 < a j) :
    ¬ (fun x => ∑' i, ENNReal.ofReal (a i) * ‖e i x‖ₑ ^ 2) =ᵐ[μ₁] 0 := by
  intro hz
  have h := lintegral_diagonal e he a ha hsum univ
  rw [Measure.restrict_univ, lintegral_congr_ae hz] at h
  simp only [Pi.zero_apply, lintegral_zero] at h
  have hmass (i : ι) : (∫ x, ‖e i x‖ ^ 2 ∂μ₁) = 1 := by
    rw [integral_cell_sq_eq, he i, one_pow]
  simp_rw [hmass, mul_one] at h
  have hpositive : 0 < ∑' i, a i := hj.trans_le (hsum.le_tsum j (fun i _ => ha i))
  exact (ne_of_gt (ENNReal.ofReal_pos.mpr hpositive)) h.symm

private theorem positive_diagonal_ne_ae_zero_of_nonzero_eigenvalue
    {A : TraceClass (Cell 1)} (hA : IsSelfAdjoint A.1)
    {w : Set (Cell 1)} (e : HilbertBasis w ℂ (Cell 1)) (a : w → ℝ)
    (heig : ∀ i, A.1 (e i) = (a i : ℂ) • e i)
    (hzero : ∀ s (hs : MeasurableSet s), tracePairing (localizeCell s hs) A = 0)
    {j : w} (hj : a j ≠ 0) :
    ¬ (fun x => ∑' i : {i // 0 < a i}, ENNReal.ofReal (a i) * ‖e i x‖ₑ ^ 2) =ᵐ[μ₁] 0 := by
  let P := {i : w | 0 < a i}
  let N := {i : w | a i < 0}
  have hc := countable_nonzero_eigenvalues hA e a heig
  have : Countable P := (hc.mono (fun i (hi : 0 < a i) => hi.ne')).to_subtype
  have : Countable N := (hc.mono (fun i (hi : a i < 0) => hi.ne)).to_subtype
  have ha := summable_abs_eigenvalues hA e a heig
  have hP : Summable (fun i : P => a i) := by
    have h : Summable (fun i : P => |a i|) := ha.comp_injective Subtype.val_injective
    exact h.congr fun i => abs_of_pos i.property
  have hN : Summable (fun i : N => -a i) := by
    have h : Summable (fun i : N => |a i|) := ha.comp_injective Subtype.val_injective
    exact h.congr fun i => abs_of_neg i.property
  rcases lt_or_gt_of_ne hj with hn | hp
  · have hneg := diagonal_ne_ae_zero (fun i : N => e i)
      (fun i => e.orthonormal.norm_eq_one i) (fun i => -a i)
      (fun i => neg_nonneg.mpr i.property.le) hN ⟨j, hn⟩ (neg_pos.mpr hn)
    intro heq
    exact hneg ((ae_spectral_diagonals_eq_of_localized_trace_zero hA e a heig hzero).symm.trans heq)
  · exact diagonal_ne_ae_zero (fun i : P => e i) (fun i => e.orthonormal.norm_eq_one i)
      (fun i => a i) (fun i => i.property.le) hP ⟨j, hp⟩ hp

end

section

private theorem rotationUnitary_add (a b : ℝ) (f : Cell 1) :
    rotationUnitary 1 a (rotationUnitary 1 b f) = rotationUnitary 1 (a + b) f := by
  apply Lp.ext
  filter_upwards [rotationUnitary_ae 1 a (rotationUnitary 1 b f),
    rotationUnitary_ae 1 b f, rotationUnitary_ae 1 (a + b) f] with x ha hb hab
  rw [ha, hb, hab, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem contraction_orthogonal_of_opposite_eigenvalues
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {W : K →L[ℂ] K} (hW : ‖W‖ ≤ 1)
    {f g : K} (hg : ‖g‖ = 1) (hfW : W f = f) (hgW : W g = -g) :
    ⟪f, g⟫_ℂ = 0 := by
  let V := star W * W
  have hV : ‖V‖ ≤ 1 := by
    calc
      _ ≤ ‖star W‖ * ‖W‖ := norm_mul_le _ _
      _ ≤ 1 := by rw [norm_star]; nlinarith [norm_nonneg W]
  have hi : (⟪g, V g⟫_ℂ).re = 1 := by
    change (⟪g, (star W * W) g⟫_ℂ).re = 1
    rw [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right,
      hgW, inner_neg_left, inner_neg_right, neg_neg, inner_self_eq_norm_sq_to_K, hg]
    norm_num
  have hVg : V g = g := by
    have hnorm : ‖V g‖ ≤ 1 := by simpa [hg] using V.le_of_opNorm_le hV g
    have hsym : (⟪V g, g⟫_ℂ).re = 1 := by
      rw [← inner_conj_symm]
      simpa only [Complex.conj_re] using hi
    have hnormdiff : ‖V g - g‖ ^ 2 ≤ 0 := by
      rw [@norm_sub_sq ℂ]
      change ‖V g‖ ^ 2 - 2 * (⟪V g, g⟫_ℂ).re + ‖g‖ ^ 2 ≤ 0
      rw [hsym, hg]
      nlinarith [(sq_le_sq₀ (norm_nonneg (V g)) zero_le_one).mpr hnorm]
    have hzero : ‖V g - g‖ = 0 := by
      apply le_antisymm ?_ (norm_nonneg _)
      by_contra! hpos
      exact (not_lt_of_ge hnormdiff) (sq_pos_of_pos hpos)
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hpair : ⟪f, g⟫_ℂ = -⟪f, g⟫_ℂ := by
    calc
      _ = ⟪f, V g⟫_ℂ := by rw [hVg]
      _ = ⟪W f, W g⟫_ℂ := by
        change ⟪f, (star W * W) g⟫_ℂ = _
        rw [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]
      _ = _ := by rw [hfW, hgW, inner_neg_right]
  linear_combination (1 / 2 : ℂ) * hpair

end

section

noncomputable section

local notation "μ₁" => (volume.restrict (Ioo (0 : ℝ) 1))

private theorem integer_nat_difference (k : ℤ) : ∃ n m : ℕ, (m : ℤ) - (n : ℤ) = k := by
  cases k with
  | ofNat m => exact ⟨0, m, by simp⟩
  | negSucc n => exact ⟨n + 1, 0, by simp [Int.negSucc_eq]⟩

set_option maxHeartbeats 500000 in
/-- On a nonzero self-adjoint cell field with zero localized traces, one
contraction cannot saturate the trace norm at every repeated modulation. -/
theorem no_repeated_modulation_norming
    {A : TraceClass (Cell 1)} (hA : IsSelfAdjoint A.1)
    {w : Set (Cell 1)} (e : HilbertBasis w ℂ (Cell 1)) (a : w → ℝ)
    (heig : ∀ i, A.1 (e i) = (a i : ℂ) • e i)
    (hzero : ∀ s (hs : MeasurableSet s), tracePairing (localizeCell s hs) A = 0)
    {j : w} (hj : a j ≠ 0)
    (W : Cell 1 →L[ℂ] Cell 1) (hW : ‖W‖ ≤ 1) (t₀ : ℝ) :
    ¬ ∀ n : ℕ, (tracePairing W
      (traceConjugate (rotationUnitary 1 (t₀ + 2 * π * n)) A)).re = ‖A‖ := by
  intro hframes
  let t (n : ℕ) := t₀ + 2 * π * n
  let U (n : ℕ) := rotationUnitary 1 (t n)
  have action (n : ℕ) (i : w) :
      (0 < a i → W (U n (e i)) = U n (e i)) ∧
        (a i < 0 → W (U n (e i)) = -U n (e i)) := by
    let b : HilbertBasis w ℂ (Cell 1) := ⟨(U n).symm.trans e.repr⟩
    have hb (i : w) : b i = U n (e i) := rfl
    have hnew (i : w) : (traceConjugate (U n) A).1 (b i) = (a i : ℂ) • b i := by
      rw [hb, traceConjugate_apply, heig, map_smul]
    have hframe : (tracePairing W (traceConjugate (U n) A)).re = ‖traceConjugate (U n) A‖ := by
      rw [norm_traceConjugate]
      exact hframes n
    simpa only [hb] using tracePairing_norming_acts_on_eigenbasis
      (traceConjugate_selfAdjoint (U n) A hA) b a hnew hW hframe i
  have hOrth (p q : w) (hp : 0 < a p) (hq : a q < 0) (n m : ℕ) :
      ⟪U n (e p), U m (e q)⟫_ℂ = 0 :=
    contraction_orthogonal_of_opposite_eigenvalues hW
      (by simp [e.orthonormal.norm_eq_one])
      ((action n p).1 hp) ((action m q).2 hq)
  have hdisj (p q : w) (hp : 0 < a p) (hq : a q < 0) :
      ∀ᵐ x ∂μ₁, e p x = 0 ∨ e q x = 0 := by
    apply ae_cell_disjoint_of_modulations_zero
    intro k
    obtain ⟨n, m, hnm⟩ := integer_nat_difference k
    have hnm' : (m : ℝ) - (n : ℝ) = (k : ℝ) := by exact_mod_cast hnm
    have htime : t n + 2 * π * (k : ℝ) = t m := by dsimp [t]; rw [← hnm']; ring
    have hmod : U n (rotationUnitary 1 (2 * π * (k : ℝ)) (e q)) = U m (e q) := by
      unfold U
      rw [rotationUnitary_add, htime]
    simpa only [hmod, LinearIsometryEquiv.inner_map_map] using
      (calc
        ⟪e p, rotationUnitary 1 (2 * π * (k : ℝ)) (e q)⟫_ℂ =
            ⟪U n (e p), U n (rotationUnitary 1 (2 * π * (k : ℝ)) (e q))⟫_ℂ :=
          ((U n).inner_map_map _ _).symm
        _ = 0 := by rw [hmod]; exact hOrth p q hp hq n m)
  have hnonzero := positive_diagonal_ne_ae_zero_of_nonzero_eigenvalue hA e a heig hzero hj
  have heq := ae_spectral_diagonals_eq_of_localized_trace_zero hA e a heig hzero
  let P := {i : w | 0 < a i}
  let N := {i : w | a i < 0}
  have hc := countable_nonzero_eigenvalues hA e a heig
  have : Countable P := (hc.mono (fun i (hi : 0 < a i) => hi.ne')).to_subtype
  have : Countable N := (hc.mono (fun i (hi : a i < 0) => hi.ne)).to_subtype
  have hpairs (p : P) (q : N) : ∀ᵐ x ∂μ₁, e p x = 0 ∨ e q x = 0 :=
    hdisj p q p.property q.property
  apply hnonzero
  filter_upwards [heq, ae_all_iff.2 (fun p => ae_all_iff.2 (hpairs p))] with x hx hd
  change (∑' i : P, ENNReal.ofReal (a i) * ‖e i x‖ₑ ^ 2) = 0
  by_cases hall : ∀ p : P, e p x = 0
  · simp [hall]
  · push_neg at hall
    obtain ⟨p, hp⟩ := hall
    have hallN (q : N) : e q x = 0 := (hd p q).resolve_left hp
    change (∑' i : P, ENNReal.ofReal (a i) * ‖e i x‖ₑ ^ 2) =
      (∑' i : N, ENNReal.ofReal (-a i) * ‖e i x‖ₑ ^ 2) at hx
    rw [hx]
    simp [hallN]

end

end

end D5.S3.Quantum.Analysis.Hankel.CauchyCell
