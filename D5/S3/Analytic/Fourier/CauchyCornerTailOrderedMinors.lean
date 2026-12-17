/- GID: D5/S3/Analytic/Fourier/CauchyCornerTailOrderedMinors
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerTailOrderedMinors
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Half-line Cauchy minors factor into two Vandermonde products and a positive integral. -/

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import D5.S3.Arith.Lattices.HilbertSmith.CauchyDeterminant

/-! # Vandermonde factorization of half-line Cauchy minors -/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Analytic.Fourier.CauchyCornerTailOrderedMinors

open MeasureTheory Set Finset
open scoped BigOperators ENNReal
open D5.S3.Arith.Lattices.HilbertSmith.CauchyDeterminant

private abbrev halfLine : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

private theorem reciprocal_pair_integrable {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Integrable (fun w => (a + w)⁻¹ * (c + w)⁻¹) halfLine := by
  let b := min a c
  have hb : 0 < b := lt_min ha hc
  have hmajor := integrableOn_add_rpow_Ioi_of_lt
    (a := (-2 : ℝ)) (c := 0) (m := b) (by norm_num) (by linarith)
  refine hmajor.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with w hw
  have hw' : 0 < w := hw
  have hbw : 0 < w + b := add_pos hw' hb
  have haw : 0 < a + w := add_pos ha hw'
  have hcw : 0 < c + w := add_pos hc hw'
  have hba : w + b ≤ a + w := by linarith [min_le_left a c]
  have hbc : w + b ≤ c + w := by linarith [min_le_right a c]
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr haw.le) (inv_nonneg.mpr hcw.le)),
    Real.rpow_neg hbw.le, Real.rpow_two, pow_two, mul_inv]
  exact mul_le_mul (inv_anti₀ hbw hba) (inv_anti₀ hbw hbc)
    (inv_nonneg.mpr hcw.le) (inv_nonneg.mpr hbw.le)

private abbrev cube (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ => halfLine)

private def determinantProduct {k : ℕ} (a c w : Fin k → ℝ) : ℝ :=
  (cauchyMatrix a w).det * (cauchyMatrix c w).det

private abbrev permutationSign {k : ℕ} (σ : Equiv.Perm (Fin k)) : ℝ :=
  ((σ.sign : ℤ) : ℝ)

private def signedTerm {k : ℕ} (a c : Fin k → ℝ)
    (σ τ : Equiv.Perm (Fin k)) (w : Fin k → ℝ) : ℝ :=
  (permutationSign σ * permutationSign τ) *
    ∏ i, (a (σ i) + w i)⁻¹ * (c (τ i) + w i)⁻¹

private theorem determinantProduct_expand {k : ℕ} (a c w : Fin k → ℝ) :
    determinantProduct a c w = ∑ τ : Equiv.Perm (Fin k), ∑ σ, signedTerm a c σ τ w := by
  rw [determinantProduct, Matrix.det_apply', Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [signedTerm, Finset.prod_mul_distrib]
  unfold cauchyMatrix
  ac_rfl

private theorem signedTerm_integrable {k : ℕ} {a c : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) (σ τ : Equiv.Perm (Fin k)) :
    Integrable (signedTerm a c σ τ) (cube k) :=
  (Integrable.fintype_prod fun i => reciprocal_pair_integrable (ha (σ i)) (hc (τ i))).const_mul _

private def composedMatrix {k : ℕ} (a c : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => ∫ w, (a i + w)⁻¹ * (c j + w)⁻¹ ∂halfLine

private theorem integral_signedTerm {k : ℕ} (a c : Fin k → ℝ)
    (σ τ : Equiv.Perm (Fin k)) :
    (∫ w, signedTerm a c σ τ w ∂cube k) =
      permutationSign (σ * τ⁻¹) * ∏ i, composedMatrix a c ((σ * τ⁻¹) i) i := by
  have hsign : permutationSign (σ * τ⁻¹) = permutationSign σ * permutationSign τ := by
    simp only [permutationSign, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv,
      Units.val_mul, Int.cast_mul]
  unfold signedTerm
  rw [← hsign, integral_const_mul,
    integral_fintype_prod_eq_prod (fun i (w : ℝ) => (a (σ i) + w)⁻¹ * (c (τ i) + w)⁻¹)]
  congr 1
  rw [← Equiv.prod_comp τ (fun i => composedMatrix a c ((σ * τ⁻¹) i) i)]
  apply Finset.prod_congr rfl
  intro i _
  simp [composedMatrix, Equiv.Perm.mul_apply]

private theorem integral_determinantProduct {k : ℕ} {a c : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    Integrable (determinantProduct a c) (cube k) ∧
      (∫ w, determinantProduct a c w ∂cube k) =
        (k.factorial : ℝ) * (composedMatrix a c).det := by
  have hexpand : determinantProduct a c =
      fun w => ∑ τ : Equiv.Perm (Fin k), ∑ σ, signedTerm a c σ τ w :=
    funext (determinantProduct_expand a c)
  rw [hexpand]
  have hterm := signedTerm_integrable ha hc
  have hsum (τ : Equiv.Perm (Fin k)) :
      Integrable (fun w => ∑ σ : Equiv.Perm (Fin k), signedTerm a c σ τ w) (cube k) :=
    integrable_finsetSum _ fun σ _ => hterm σ τ
  refine ⟨integrable_finsetSum _ fun τ _ => hsum τ, ?_⟩
  rw [integral_finsetSum _ (fun τ _ => hsum τ)]
  calc
    _ = ∑ _τ : Equiv.Perm (Fin k), (composedMatrix a c).det := by
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [integral_finsetSum _ (fun σ _ => hterm σ τ)]
      simp_rw [integral_signedTerm]
      rw [Matrix.det_apply']
      exact Equiv.sum_comp (Equiv.mulRight τ⁻¹)
        (fun σ => permutationSign σ * ∏ i, composedMatrix a c (σ i) i)
    _ = _ := by simp [Fintype.card_perm]

private theorem orderedDifferences_pos {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) :
    0 < orderedDifferences a := by
  unfold orderedDifferences
  exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
    sub_pos.mpr (ha (Finset.mem_Ioi.mp hj))

private theorem determinantProduct_formula {k : ℕ} {a c w : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) (hw : ∀ i, 0 < w i) :
    determinantProduct a c w =
      orderedDifferences a * orderedDifferences c * orderedDifferences w ^ 2 /
        (cauchyDenominator a w * cauchyDenominator c w) := by
  rw [determinantProduct, det_cauchyMatrix a w (fun i j => (add_pos (ha i) (hw j)).ne'),
    det_cauchyMatrix c w (fun i j => (add_pos (hc i) (hw j)).ne'), div_mul_div_comm, pow_two]
  congr 1
  ac_rfl

private theorem cauchyDenominator_pos {k : ℕ} {a w : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) (hw : ∀ i, 0 < w i) : 0 < cauchyDenominator a w := by
  unfold cauchyDenominator
  exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => add_pos (ha i) (hw j)

private def reducedIntegrand {k : ℕ} (a c w : Fin k → ℝ) : ℝ :=
  orderedDifferences w ^ 2 / (cauchyDenominator a w * cauchyDenominator c w)

private theorem ae_positive_coordinates (k : ℕ) : ∀ᵐ w ∂cube k, ∀ i, 0 < w i :=
  ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae (i := i)).eventually
    (ae_restrict_mem (μ := volume) measurableSet_Ioi)

private theorem ae_determinantProduct_factor {k : ℕ} {a c : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    determinantProduct a c =ᵐ[cube k]
      fun w => (orderedDifferences a * orderedDifferences c) * reducedIntegrand a c w := by
  filter_upwards [ae_positive_coordinates k] with w hw
  rw [determinantProduct_formula ha hc hw, reducedIntegrand, mul_div_assoc]

private theorem reducedIntegrand_integrable {k : ℕ} {a c : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    Integrable (reducedIntegrand a c) (cube k) := by
  let offsets : Finset ℝ := insert 1 (Finset.univ.image fun i => min (a i) (c i))
  have hoffsets : offsets.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let b := offsets.min' hoffsets
  have hb : 0 < b := by
    have hmem : b ∈ offsets := offsets.min'_mem hoffsets
    rcases Finset.mem_insert.mp hmem with heq | hmem
    · rw [heq]
      exact zero_lt_one
    · obtain ⟨i, _, hi⟩ := mem_image.mp hmem
      rw [← hi]
      exact lt_min (ha i) (hc i)
  let ε := b / ((k : ℝ) + 1)
  have hε : 0 < ε := div_pos hb (by positivity)
  let ref (i : Fin k) : ℝ := ((i.val : ℝ) + 1) * ε
  have href i : 0 < ref i := mul_pos (by positivity) hε
  have hrefMono : StrictMono ref := by
    intro i j hij
    exact mul_lt_mul_of_pos_right
      (add_lt_add_left (by exact_mod_cast (show i.val < j.val from hij)) 1) hε
  have href_le i : ref i ≤ min (a i) (c i) := by
    calc
      ref i ≤ ((k : ℝ) + 1) * ε :=
        mul_le_mul_of_nonneg_right (add_le_add_left (by exact_mod_cast i.isLt.le) 1) hε.le
      _ = b := mul_div_cancel₀ _ (by positivity)
      _ ≤ _ := offsets.min'_le _ (Finset.mem_insert_of_mem (mem_image_of_mem _ (Finset.mem_univ i)))
  have hv := mul_pos (orderedDifferences_pos hrefMono) (orderedDifferences_pos hrefMono)
  have hrefInt : Integrable (reducedIntegrand ref ref) (cube k) := by
    have hscaled := (integral_determinantProduct href href).1.const_mul
      (orderedDifferences ref * orderedDifferences ref)⁻¹
    refine hscaled.congr ?_
    filter_upwards [ae_determinantProduct_factor href href] with w hw
    rw [hw, ← mul_assoc, inv_mul_cancel₀ hv.ne', one_mul]
  refine hrefInt.mono' ?_ ?_
  · unfold reducedIntegrand orderedDifferences cauchyDenominator
    exact AEMeasurable.aestronglyMeasurable (by fun_prop)
  filter_upwards [ae_positive_coordinates k] with w hw
  have hden_le {x : Fin k → ℝ} (hx : ∀ i, ref i ≤ x i) :
      cauchyDenominator ref w ≤ cauchyDenominator x w := by
    unfold cauchyDenominator
    exact Finset.prod_le_prod₀
      (fun i _ => Finset.prod_nonneg fun j _ => (add_pos (href i) (hw j)).le)
      (fun i _ => Finset.prod_le_prod₀ (fun j _ => (add_pos (href i) (hw j)).le)
        fun j _ => add_le_add_left (hx i) (w j))
  have hdena := cauchyDenominator_pos ha hw
  have hdenc := cauchyDenominator_pos hc hw
  have hdenref := cauchyDenominator_pos href hw
  have hden := mul_le_mul (hden_le fun i => (href_le i).trans (min_le_left _ _))
    (hden_le fun i => (href_le i).trans (min_le_right _ _)) hdenref.le hdena.le
  unfold reducedIntegrand
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (mul_pos hdena hdenc).le)]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hdenref hdenref) hden

/-- The half-line Cauchy minor is the product of the two offset Vandermondes and
a strictly positive normalized integral, for all positive offsets. -/
theorem cauchy_corner_tail_minor_factorization
    (k : ℕ) (A C : Fin k → ℝ) (hA : ∀ i, 0 < A i) (hC : ∀ j, 0 < C j) :
    let J := (∫ W, orderedDifferences W ^ 2 / (cauchyDenominator A W * cauchyDenominator C W)
      ∂Measure.pi (fun _ : Fin k => volume.restrict (Ioi (0 : ℝ)))) / (k.factorial : ℝ)
    0 < J ∧ Matrix.det (fun i j => ∫ w in Ioi (0 : ℝ),
      (A i + w)⁻¹ * (C j + w)⁻¹ : Matrix (Fin k) (Fin k) ℝ) =
      orderedDifferences A * orderedDifferences C * J := by
  change 0 < (∫ w, reducedIntegrand A C w ∂cube k) / (k.factorial : ℝ) ∧
    (composedMatrix A C).det =
      orderedDifferences A * orderedDifferences C *
        ((∫ w, reducedIntegrand A C w ∂cube k) / (k.factorial : ℝ))
  have hden {w : Fin k → ℝ} (hw : ∀ i, 0 < w i) :
      0 < cauchyDenominator A w * cauchyDenominator C w :=
    mul_pos (cauchyDenominator_pos hA hw) (cauchyDenominator_pos hC hw)
  have hnonneg : 0 ≤ᵐ[cube k] reducedIntegrand A C := by
    filter_upwards [ae_positive_coordinates k] with w hw
    exact div_nonneg (sq_nonneg _) (hden hw).le
  have hpos : 0 < ∫ w, reducedIntegrand A C w ∂cube k := by
    rw [integral_pos_iff_support_of_nonneg_ae hnonneg (reducedIntegrand_integrable hA hC)]
    let cell (i : Fin k) := Ioo (2 * (i.val : ℝ) + 1) (2 * (i.val : ℝ) + 2)
    let box := Set.pi Set.univ cell
    have hcell (i : Fin k) : cell i ⊆ Ioi (0 : ℝ) := by
      intro t ht
      change 2 * (i.val : ℝ) + 1 < t ∧ t < 2 * (i.val : ℝ) + 2 at ht
      change 0 < t
      linarith [Nat.cast_nonneg (α := ℝ) i.val]
    have hmass : cube k box = 1 := by
      rw [Measure.pi_pi]
      apply Finset.prod_eq_one
      intro i _
      rw [Measure.restrict_apply (s := Ioi (0 : ℝ)) (show MeasurableSet (cell i) from
        measurableSet_Ioo), Set.inter_eq_left.mpr (hcell i), Real.volume_Ioo]
      rw [show 2 * (i.val : ℝ) + 2 - (2 * (i.val : ℝ) + 1) = 1 by ring,
        ENNReal.ofReal_one]
    have hsubset : box ⊆ Function.support (reducedIntegrand A C) := by
      intro w hw
      have hwcell (i : Fin k) : w i ∈ cell i := hw i (Set.mem_univ i)
      have hwpos (i : Fin k) : 0 < w i := hcell i (hwcell i)
      have hwMono : StrictMono w := by
        intro i j hij
        have hij' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
          exact_mod_cast (show i.val + 1 ≤ j.val from hij)
        exact (hwcell i).2.trans_le (by linarith [(hwcell j).1])
      exact (div_pos (pow_pos (orderedDifferences_pos hwMono) 2) (hden hwpos)).ne'
    calc
      0 < (1 : ℝ≥0∞) := zero_lt_one
      _ = cube k box := hmass.symm
      _ ≤ _ := measure_mono hsubset
  have hfact : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  refine ⟨div_pos hpos hfact, ?_⟩
  have hidentity := (integral_determinantProduct hA hC).2
  rw [integral_congr_ae (ae_determinantProduct_factor hA hC), integral_const_mul] at hidentity
  rw [← mul_div_assoc, eq_div_iff hfact.ne', mul_comm (composedMatrix A C).det]
  exact hidentity.symm

end D5.S3.Analytic.Fourier.CauchyCornerTailOrderedMinors
