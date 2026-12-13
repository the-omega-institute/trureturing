/- GID: D5/S3/Analytic/Fourier/CauchyCornerTailOrderedMinors
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerTailOrderedMinors
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: The continued half-line Cauchy kernel has strictly positive ordered minors. -/

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import D5.S3.Arith.Lattices.HilbertSmith.CauchyDeterminant

/-! # Strict ordered minors of the continued half-line Cauchy tail -/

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

private theorem composedMatrix_det_pos {k : ℕ} {a c : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i)
    (haMono : StrictMono a) (hcMono : StrictMono c) : 0 < (composedMatrix a c).det := by
  obtain ⟨hint, hidentity⟩ := integral_determinantProduct ha hc
  have hden {w : Fin k → ℝ} (hw : ∀ i, 0 < w i) :
      0 < cauchyDenominator a w * cauchyDenominator c w :=
    mul_pos (cauchyDenominator_pos ha hw) (cauchyDenominator_pos hc hw)
  have hab : 0 < orderedDifferences a * orderedDifferences c :=
    mul_pos (orderedDifferences_pos haMono) (orderedDifferences_pos hcMono)
  have hcoords : ∀ᵐ w ∂cube k, ∀ i, 0 < w i := by
    refine ae_all_iff.mpr fun i => ?_
    exact (Measure.tendsto_eval_ae_ae (i := i)).eventually
      (ae_restrict_mem (μ := volume) measurableSet_Ioi)
  have hnonneg : 0 ≤ᵐ[cube k] determinantProduct a c := by
    filter_upwards [hcoords] with w hw
    rw [determinantProduct_formula ha hc hw]
    exact div_nonneg (mul_nonneg hab.le (sq_nonneg _)) (hden hw).le
  have hpos : 0 < ∫ w, determinantProduct a c w ∂cube k := by
    rw [integral_pos_iff_support_of_nonneg_ae hnonneg hint]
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
    have hsubset : box ⊆ Function.support (determinantProduct a c) := by
      intro w hw
      have hwcell (i : Fin k) : w i ∈ cell i := hw i (Set.mem_univ i)
      have hwpos (i : Fin k) : 0 < w i := hcell i (hwcell i)
      have hwMono : StrictMono w := by
        intro i j hij
        have hij' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
          exact_mod_cast (show i.val + 1 ≤ j.val from hij)
        exact (hwcell i).2.trans_le (by linarith [(hwcell j).1])
      rw [Function.mem_support, determinantProduct_formula ha hc hwpos]
      exact (div_pos (mul_pos hab (pow_pos (orderedDifferences_pos hwMono) 2))
        (hden hwpos)).ne'
    calc
      0 < (1 : ℝ≥0∞) := zero_lt_one
      _ = cube k box := hmass.symm
      _ ≤ _ := measure_mono hsubset
  rw [hidentity] at hpos
  exact pos_of_mul_pos_right hpos (Nat.cast_nonneg k.factorial)

/-- Every finite ordered minor of the continued real half-line Cauchy tail is strictly positive. -/
theorem cauchy_corner_tail_ordered_minors_pos
    (m N delta : ℝ) (_hm : 0 < m) (hN : 0 < N) (hdelta : 0 ≤ delta) (hdeltaN : delta < N)
    (k : ℕ) (U X : Fin k → ℝ) (hU : StrictMono U) (hX : StrictMono X)
    (hUm : ∀ i, U i ∈ Ioo 0 m) (hXm : ∀ i, X i ∈ Ioo 0 m) :
    0 < Matrix.det (fun i j => ∫ w in Ioi (0 : ℝ),
      (U i + w + delta)⁻¹ * (2 * N + X j + w - delta)⁻¹ : Matrix (Fin k) (Fin k) ℝ) := by
  let a (i : Fin k) := U i + delta
  let c (j : Fin k) := 2 * N + X j - delta
  have hpos := composedMatrix_det_pos (a := a) (c := c)
    (fun i => add_pos_of_pos_of_nonneg (hUm i).1 hdelta)
    (fun j => by dsimp [c]; linarith [(hXm j).1])
    (fun i j hij => by dsimp [a]; linarith [hU hij])
    (fun i j hij => by dsimp [c]; linarith [hX hij])
  have hentry : (fun i j => ∫ w in Ioi (0 : ℝ),
      (U i + w + delta)⁻¹ * (2 * N + X j + w - delta)⁻¹ : Matrix (Fin k) (Fin k) ℝ) =
      composedMatrix a c := by
    apply Matrix.ext
    intro i j
    unfold composedMatrix
    congr 1
    funext w
    dsimp [a, c]
    rw [show U i + w + delta = U i + delta + w by ring,
      show 2 * N + X j + w - delta = 2 * N + X j - delta + w by ring]
  rwa [hentry]

end D5.S3.Analytic.Fourier.CauchyCornerTailOrderedMinors
