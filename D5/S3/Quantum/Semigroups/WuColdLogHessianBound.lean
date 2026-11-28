/- GID: D5/S3/Quantum/Semigroups/WuColdLogHessianBound
   generality: I
   mirror-B: D5/B/S3/Quantum/Semigroups/WuColdLogHessianBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A uniform bound of 784 for the coefficient-scaled physical mixed CFC derivative and Hessian variation. -/

import D5.S3.Quantum.Semigroups.WuRealResolventExpansion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

/-!
The real resolvent estimate for the cold spectral logarithm in Wu (3.54).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

namespace WuColdLogHessianBound

open D5.S3.Quantum.Semigroups
open WuCubicOperatorBridge (Mat Occupation)
open WuUniformGibbsWeightedCubic (Q M relativeRoot scaleEntry weightedSq weightedSq_nonneg)
open WuRepeatedMiddleCubic (alpha)
open WuClosedResolventCycles
  (coldScalar lowCount cycleBlocks resolventWord resolventCycleTerm trace_resolventWord_eq_sum)
open WuRealWeightedResolvent
  (realResolventWord weighted_cycle_trace_individual_le abs_pairedCubicScalar_le)
open WuRealResolventExpansion
  (directions perturbedWord norm_trace_perturbedWord_bounds trace_reindex_perturbedWord)
open WuRealResolventDifferentiation (orderedThird thirdMatrix)
open D5.S3.Quantum.Divergence.ConditionalHockeyStickOrthogonalReduction (trace_reindex)
open private realResolventScalar coldScalar_realResolventScalar from
  D5.S3.Quantum.Semigroups.WuRealWeightedResolvent
open private alpha_nonneg_le_quarter from D5.S3.Quantum.Semigroups.WuClosedResolventCycles
open private cubicSecond from D5.S3.Quantum.Semigroups.WuRealResolventDifferentiation

private def cubicWord (t : ℝ) (X : Fin 3 → Mat) : Mat :=
  M t (X 0) * M t (X 1) * M t (X 2)

private def cubicCycle (t : ℝ) (X : Fin 3 → Mat) (c : Fin 3 → Q) : ℂ :=
  (↑(t ^ lowCount c : ℝ) : ℂ) * (cycleBlocks X c).trace

private theorem ofFn_three {α : Type*} (f : Fin 3 → α) :
    List.ofFn f = [f 0, f 1, f 2] := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] <;> rfl

private theorem trace_cubicWord_eq_sum {t : ℝ} (ht : 0 ≤ t) (X : Fin 3 → Mat) :
    (cubicWord t X).trace = ∑ c : Fin 3 → Q, cubicCycle t X c := by
  have hOne : coldScalar (fun _ => (1 : ℂ)) = (1 : Mat) :=
    Matrix.diagonal_one
  simpa [resolventWord, resolventCycleTerm, hOne, ofFn_three, cubicWord,
    cubicCycle, mul_assoc] using
    (trace_resolventWord_eq_sum ht (fun _ => (1 : ℂ)) X)

private theorem norm_cubicCycle_le {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (K Y : Mat) (k : Fin 3) (c : Fin 3 → Q) :
    ‖cubicCycle t (directions k K Y) c‖ ≤ 2 * (weightedSq t Y * ‖K‖) := by
  have e₀ : (Finset.univ.erase (1 : Fin 3)).erase 2 = {0} := by decide
  have e₁ : (Finset.univ.erase (0 : Fin 3)).erase 2 = {1} := by decide
  have e₂ : (Finset.univ.erase (0 : Fin 3)).erase 1 = {2} := by decide
  rw [cubicCycle, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht _)]
  fin_cases k
  · simpa [e₀, directions] using
      weighted_cycle_trace_individual_le (by decide : 3 ≤ 3) ht ht1 c
        (directions 0 K Y) Y (a := 1) (b := 2) (by decide)
        (by simp [directions]) (by simp [directions])
  · simpa [e₁, directions] using
      weighted_cycle_trace_individual_le (by decide : 3 ≤ 3) ht ht1 c
        (directions 1 K Y) Y (a := 0) (b := 2) (by decide)
        (by simp [directions]) (by simp [directions])
  · simpa [e₂, directions] using
      weighted_cycle_trace_individual_le (by decide : 3 ≤ 3) ht ht1 c
        (directions 2 K Y) Y (a := 0) (b := 1) (by decide)
        (by simp [directions]) (by simp [directions])

/-- The constant cubic word for each of the three positions of the unmarked direction. -/
theorem norm_trace_cubicWord_le {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (K Y : Mat) (k : Fin 3) :
    ‖(cubicWord t (directions k K Y)).trace‖ ≤ 16 * weightedSq t Y * ‖K‖ := by
  rw [trace_cubicWord_eq_sum ht]
  calc
    _ ≤ ∑ c : Fin 3 → Q, ‖cubicCycle t (directions k K Y) c‖ := norm_sum_le _ _
    _ ≤ ∑ _c : Fin 3 → Q, 2 * (weightedSq t Y * ‖K‖) :=
      Finset.sum_le_sum fun c _ => norm_cubicCycle_le ht ht1 K Y k c
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring

private def coldLevel (t : ℝ) (i : Q) : ℝ := if i = 0 then t else 1

/-- The first label occurs twice because the trace word returns to it. -/
private def tailLevels (t : ℝ) (c : Fin 3 → Q) : Fin 4 → ℝ :=
  ![coldLevel t (c 0), coldLevel t (c 0), coldLevel t (c 1), coldLevel t (c 2)]

private def pairedScalar (t s : ℝ) (c : Fin 3 → Q) : ℝ :=
  (s + 1)⁻¹ - s ^ 3 * (∏ j : Fin 4, (s + tailLevels t c j)⁻¹)

private def orderedKernel (t s : ℝ) (H : Mat) (X : Fin 3 → Mat) : ℂ :=
  (↑((s + 1)⁻¹ : ℝ) : ℂ) * (cubicWord t X).trace -
    (s : ℂ) ^ 3 * (perturbedWord t s H X).trace

private theorem perturbedWord_zero_eq_realResolventWord {t s : ℝ} (X : Fin 3 → Mat) :
    perturbedWord t s 0 X = realResolventWord t s X := by
  have hshift : ((s : ℂ) • (1 : Mat) + M t 1)⁻¹ = WuRealResolventDifferentiation.resolvent (M t 1) s := by
    rw [WuRealResolventDifferentiation.resolvent, add_comm] <;> rfl
  have hshift' : (s • (1 : Mat) + M t 1)⁻¹ =
      WuRealResolventDifferentiation.resolvent (M t 1) s := hshift
  simp [perturbedWord, realResolventWord, hshift', mul_assoc]

/-- Exact degree-zero pairing on the same eight cycles as the constant cubic word. -/
theorem orderedKernel_zero_eq_sum {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (X : Fin 3 → Mat) :
    orderedKernel t s 0 X =
      ∑ c : Fin 3 → Q, (pairedScalar t s c : ℂ) * cubicCycle t X c := by
  have hr : (perturbedWord t s 0 X).trace =
      ∑ c : Fin 3 → Q, resolventCycleTerm t (fun i => (realResolventScalar t s i : ℂ)) X c := by
    rw [perturbedWord_zero_eq_realResolventWord, realResolventWord,
      ← coldScalar_realResolventScalar ht hs]
    exact trace_resolventWord_eq_sum ht.le _ X
  rw [orderedKernel, trace_cubicWord_eq_sum ht.le, hr, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [resolventCycleTerm]
  rw [Fin.prod_univ_three]
  have h₀ : tailLevels t c 0 = coldLevel t (c 0) := rfl
  have h₁ : tailLevels t c 1 = coldLevel t (c 0) := rfl
  have h₂ : tailLevels t c 2 = coldLevel t (c 1) := rfl
  have h₃ : tailLevels t c 3 = coldLevel t (c 2) := rfl
  simp only [pairedScalar, Fin.prod_univ_four, h₀, h₁, h₂, h₃, cubicCycle,
    realResolventScalar, coldLevel, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_inv]
  ring

/-- The paired degree-zero tail makes the power of the large shift integrable. -/
theorem norm_orderedKernel_zero_large {t s : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hs : 1 ≤ s) (K Y : Mat) (k : Fin 3) :
    ‖orderedKernel t s 0 (directions k K Y)‖ ≤
      (16 * weightedSq t Y * ‖K‖) * (4 * (s ^ 2)⁻¹) := by
  have hs0 : 0 ≤ s := by linarith
  have hlevel₀ (i : Q) : 0 ≤ coldLevel t i := by
    unfold coldLevel
    split <;> positivity
  have hlevel₁ (i : Q) : coldLevel t i ≤ 1 := by
    unfold coldLevel
    split
    · exact ht1
    · exact le_rfl
  have ha₀ (c : Fin 3 → Q) (j : Fin 4) : 0 ≤ tailLevels t c j := by
    fin_cases j <;> simp only [tailLevels, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
      exact hlevel₀ _
  have ha₁ (c : Fin 3 → Q) (j : Fin 4) : tailLevels t c j ≤ 1 := by
    fin_cases j <;> simp only [tailLevels, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
      exact hlevel₁ _
  rw [orderedKernel_zero_eq_sum ht hs0]
  calc
    _ ≤ ∑ c : Fin 3 → Q, ‖(pairedScalar t s c : ℂ) * cubicCycle t (directions k K Y) c‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _c : Fin 3 → Q, (4 / s ^ 2) * (2 * (weightedSq t Y * ‖K‖)) := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (abs_pairedCubicScalar_le hs _ (ha₀ c) (ha₁ c))
        (norm_cubicCycle_le ht.le ht1 K Y k c) (norm_nonneg _) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
      ring

private def geometricFactor (H : Mat) : ℝ := (1 - 2 * ‖H‖)⁻¹ ^ (4 : ℕ)

private theorem norm_orderedKernel_small {t s : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) {H : Mat} (hH : 2 * ‖H‖ < 1) (K Y : Mat) (k : Fin 3) :
    ‖orderedKernel t s H (directions k K Y)‖ ≤
      (16 * weightedSq t Y * ‖K‖) * ((s + 1)⁻¹ + geometricFactor H * (s + t)⁻¹) := by
  have hi : 0 ≤ (s + 1)⁻¹ := by positivity
  have hCub := norm_trace_cubicWord_le ht.le ht1 K Y k
  have hRes := (norm_trace_perturbedWord_bounds ht ht1 hs hH K Y k).1 hs1
  change _ ≤ _ * (s + t)⁻¹ * geometricFactor H at hRes
  unfold orderedKernel
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hi, Real.norm_of_nonneg hs]
  calc
    _ ≤ (s + 1)⁻¹ * (16 * weightedSq t Y * ‖K‖) +
        (16 * weightedSq t Y * ‖K‖) * (s + t)⁻¹ * geometricFactor H :=
      add_le_add (mul_le_mul_of_nonneg_left hCub hi) hRes
    _ = _ := by ring

private theorem norm_orderedKernel_large {t s : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hs : 1 ≤ s) {H : Mat} (hH : 2 * ‖H‖ < 1) (K Y : Mat) (k : Fin 3) :
    ‖orderedKernel t s H (directions k K Y)‖ ≤
      (16 * weightedSq t Y * ‖K‖) * ((4 + (geometricFactor H - 1)) * (s ^ 2)⁻¹) := by
  let X := directions k K Y
  have hs0 : 0 ≤ s := by linarith
  have hPair := norm_orderedKernel_zero_large ht ht1 hs K Y k
  have hRes := (norm_trace_perturbedWord_bounds ht ht1 hs0 hH K Y k).2 hs
  change s ^ 3 * ‖(perturbedWord t s H X).trace - (perturbedWord t s 0 X).trace‖ ≤
    (16 * weightedSq t Y * ‖K‖) * s ^ (-2 : ℤ) * (geometricFactor H - 1) at hRes
  simp only [zpow_neg, zpow_ofNat] at hRes
  have hSplit : orderedKernel t s H X = orderedKernel t s 0 X -
      (s : ℂ) ^ 3 * ((perturbedWord t s H X).trace - (perturbedWord t s 0 X).trace) := by
    unfold orderedKernel
    ring
  rw [hSplit]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0]
  calc
    _ ≤ (16 * weightedSq t Y * ‖K‖) * (4 * (s ^ 2)⁻¹) +
        (16 * weightedSq t Y * ‖K‖) * (s ^ 2)⁻¹ * (geometricFactor H - 1) :=
      add_le_add hPair hRes
    _ = _ := by ring

private abbrev FinMat := Matrix (Fin 4) (Fin 4) ℂ

private abbrev occupationBasis : Occupation ≃ Fin 4 := finProdFinEquiv

private def E : Mat ≃ₐ[ℂ] FinMat := Matrix.reindexAlgEquiv ℂ ℂ occupationBasis

private theorem reindex_smul (a : ℝ) (X : Mat) : E (a • X) = a • E X := rfl

private theorem trace_reindex_thirdMatrix (t s : ℝ) (H K Y : Mat) :
    (thirdMatrix (E (M t (1 + H))) (E (M t K)) (E (M t Y)) s).trace =
      2 * ∑ k : Fin 3, orderedKernel t s H (directions k K Y) := by
  let A := E (M t (1 + H))
  let Z := E (M t K)
  let V := E (M t Y)
  let C := fun k : Fin 3 => (cubicWord t (directions k K Y)).trace
  let R := fun k : Fin 3 => (perturbedWord t s H (directions k K Y)).trace
  have hc (k : Fin 3) :
      (E (M t (directions k K Y 0)) * E (M t (directions k K Y 1)) *
        E (M t (directions k K Y 2))).trace = C k := by
    rw [← map_mul, ← map_mul]
    exact trace_reindex occupationBasis _
  have hr (k : Fin 3) := trace_reindex_perturbedWord occupationBasis t s H (directions k K Y)
  have hC : (cubicSecond Z V).trace = C 0 + C 1 + C 2 := by
    rw [← hc 0, ← hc 1, ← hc 2]
    simp only [cubicSecond, Matrix.trace_add]
    simp [directions, Z, V] <;> ring
  have hR : (orderedThird (WuRealResolventDifferentiation.resolvent A s) Z V).trace = R 0 + R 1 + R 2 := by
    change _ = (perturbedWord t s H (directions 0 K Y)).trace +
      (perturbedWord t s H (directions 1 K Y)).trace +
      (perturbedWord t s H (directions 2 K Y)).trace
    rw [← hr 0, ← hr 1, ← hr 2]
    simp [orderedThird, Matrix.trace_add, directions, A, E, Z, V]
  change (thirdMatrix A Z V s).trace = _
  calc
    _ = (↑((1 + s)⁻¹ : ℝ) : ℂ) * ((cubicSecond Z V).trace + (cubicSecond Z V).trace) -
        (s : ℂ) ^ 3 * ((orderedThird (WuRealResolventDifferentiation.resolvent A s) Z V).trace +
          (orderedThird (WuRealResolventDifferentiation.resolvent A s) Z V).trace) := by
      simp only [thirdMatrix, two_nsmul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
        Complex.real_smul, Complex.ofReal_pow]
    _ = _ := by
      rw [hC, hR, add_comm (1 : ℝ) s, Fin.sum_univ_three]
      simp only [C, R, orderedKernel]
      ring

private theorem abs_trace_thirdMatrix_le (t s : ℝ) (H K Y : Mat) {b : ℝ}
    (hb : ∀ k : Fin 3, ‖orderedKernel t s H (directions k K Y)‖ ≤ b) :
    |(thirdMatrix (E (M t (1 + H))) (E (M t K)) (E (M t Y)) s).trace.re| ≤ 6 * b := by
  rw [trace_reindex_thirdMatrix]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_ofNat]
  calc
    _ ≤ 2 * ∑ k : Fin 3, ‖orderedKernel t s H (directions k K Y)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ ≤ 2 * ∑ _k : Fin 3, b :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hb k) (by norm_num)
    _ = _ := by simp [Fin.sum_univ_three] <;> ring

private theorem shiftedInv_integrableOn {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => (s + a)⁻¹) (Ioc 0 1) := by
  have h : ContinuousOn (fun s : ℝ => (s + a)⁻¹) (Icc 0 1) :=
    (continuous_id.add continuous_const).continuousOn.inv₀
      (fun s hs => (add_pos_of_nonneg_of_pos hs.1 ha).ne')
  exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem integral_shiftedInv {a : ℝ} (ha : 0 < a) :
    (∫ s in Ioc (0 : ℝ) 1, (s + a)⁻¹) = Real.log ((1 + a) / a) := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right (fun x : ℝ => x⁻¹)]
  simpa only [zero_add] using integral_inv_of_pos ha (by positivity : 0 < 1 + a)

private theorem rpow_neg_two (s : ℝ) : s ^ (-2 : ℝ) = (s ^ 2)⁻¹ := by
  simp only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat]

private theorem inverseSquare_integrableOn :
    IntegrableOn (fun s : ℝ => (s ^ 2)⁻¹) (Ioi 1) := by
  simpa only [rpow_neg_two] using
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)

private theorem integral_inverseSquare :
    (∫ s in Ioi (1 : ℝ), (s ^ 2)⁻¹) = 1 := by
  have h := integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
    (by norm_num : (0 : ℝ) < 1)
  simpa [rpow_neg_two] using (show
    (∫ s in Ioi (1 : ℝ), s ^ (-2 : ℝ)) = 1 by
      rw [h]
      norm_num)

private theorem abs_integral_thirdMatrix_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {H : Mat} (hH : 2 * ‖H‖ < 1) (K Y : Mat)
    (hi : IntegrableOn (fun s : ℝ =>
      (thirdMatrix (E (M t (1 + H))) (E (M t K)) (E (M t Y)) s).trace.re) (Ioi 0)) :
    |∫ s in Ioi (0 : ℝ),
        (thirdMatrix (E (M t (1 + H))) (E (M t K)) (E (M t Y)) s).trace.re| ≤
      (96 * weightedSq t Y * ‖K‖) *
        (Real.log 2 + geometricFactor H * Real.log ((1 + t) / t) + 4 +
          (geometricFactor H - 1)) := by
  let f (s : ℝ) := (thirdMatrix (E (M t (1 + H))) (E (M t K)) (E (M t Y)) s).trace.re
  let C : ℝ := 96 * weightedSq t Y * ‖K‖
  let G := geometricFactor H
  have hfL : IntegrableOn f (Ioc 0 1) :=
    hi.mono_set fun _ hs => hs.1
  have hfU : IntegrableOn f (Ioi 1) :=
    hi.mono_set (by
      intro s hs
      exact show 0 < s from lt_trans (by norm_num : (0 : ℝ) < 1) hs)
  have hL₁ := shiftedInv_integrableOn (show (0 : ℝ) < 1 by norm_num)
  have hLt := shiftedInv_integrableOn ht
  have hL : IntegrableOn (fun s : ℝ => C * ((s + 1)⁻¹ + G * (s + t)⁻¹)) (Ioc 0 1) :=
    (hL₁.add (hLt.const_mul G)).const_mul C
  have hU : IntegrableOn (fun s : ℝ => (C * (4 + (G - 1))) * (s ^ 2)⁻¹) (Ioi 1) :=
    inverseSquare_integrableOn.const_mul _
  have hlow : (∫ s in Ioc (0 : ℝ) 1, |f s|) ≤ C * (Real.log 2 + G * Real.log ((1 + t) / t)) := by
    calc
      _ ≤ ∫ s in Ioc (0 : ℝ) 1, C * ((s + 1)⁻¹ + G * (s + t)⁻¹) := by
        apply setIntegral_mono_on (by simpa only [IntegrableOn, Real.norm_eq_abs] using hfL.norm) hL
          measurableSet_Ioc
        intro s hs
        have h := abs_trace_thirdMatrix_le t s H K Y
          (norm_orderedKernel_small ht ht1 hs.1.le hs.2 hH K Y)
        change |f s| ≤ _
        convert h using 1 <;> dsimp only [C, G] <;> ring
      _ = _ := by
        rw [integral_const_mul, integral_add hL₁ (hLt.const_mul G),
          integral_const_mul, integral_shiftedInv ht,
          integral_shiftedInv (show (0 : ℝ) < 1 by norm_num)]
        norm_num
  have hhigh : (∫ s in Ioi (1 : ℝ), |f s|) ≤ C * (4 + (G - 1)) := by
    calc
      _ ≤ ∫ s in Ioi (1 : ℝ), (C * (4 + (G - 1))) * (s ^ 2)⁻¹ := by
        apply setIntegral_mono_on (by simpa only [IntegrableOn, Real.norm_eq_abs] using hfU.norm) hU
          measurableSet_Ioi
        intro s hs
        have h := abs_trace_thirdMatrix_le t s H K Y
          (norm_orderedKernel_large ht ht1 hs.le hH K Y)
        change |f s| ≤ _
        convert h using 1 <;> dsimp only [C, G] <;> ring
      _ = _ := by rw [integral_const_mul, integral_inverseSquare, mul_one]
  have hfs : IntegrableOn (fun s => |f s|) (Ioc 0 1) := by
    simpa only [IntegrableOn, Real.norm_eq_abs] using hfL.norm
  have hft : IntegrableOn (fun s => |f s|) (Ioi 1) := by
    simpa only [IntegrableOn, Real.norm_eq_abs] using hfU.norm
  change |∫ s in Ioi (0 : ℝ), f s| ≤ _
  calc
    _ ≤ ∫ s in Ioi (0 : ℝ), |f s| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0 : ℝ))) f)
    _ = (∫ s in Ioc (0 : ℝ) 1, |f s|) + ∫ s in Ioi (1 : ℝ), |f s| := by
      rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num),
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hfs hft]
    _ ≤ C * (Real.log 2 + G * Real.log ((1 + t) / t)) + C * (4 + (G - 1)) :=
      add_le_add hlow hhigh
    _ = _ := by dsimp only [C, G]; ring

private theorem alpha_log_le {t : ℝ} (ht : 0 < t) (ht32 : t ≤ 1 / 32) :
    alpha (1 / t) * Real.log ((1 + t) / t) ≤ 3 / 4 + 1 / 128 := by
  let R : ℝ := 1 / t
  have hR32 : 32 ≤ R := (le_div_iff₀ ht).2 (by linarith)
  have hR1 : 1 < R := by linarith
  have hlog := Real.log_pos hR1
  have hbase : 0 < R ^ 2 + R + 1 := by positivity
  have hcancel : alpha R * Real.log R = 3 * (R ^ 2 - 1) / (4 * (R ^ 2 + R + 1)) := by
    rw [alpha, if_neg hR1.ne.symm]
    field_simp [hlog.ne', hbase.ne'] <;> ring
  have hRlog : alpha R * Real.log R ≤ 3 / 4 := by
    rw [hcancel, div_le_iff₀ (show 0 < 4 * (R ^ 2 + R + 1) by positivity)]
    linarith
  obtain ⟨ha₀, ha₁⟩ := alpha_nonneg_le_quarter ht ht32
  change 0 ≤ alpha R at ha₀
  change alpha R ≤ 1 / 4 at ha₁
  have htlog : Real.log (1 + t) ≤ t := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + t by positivity)]
  have hsmall : alpha R * Real.log (1 + t) ≤ 1 / 128 := by
    calc
      _ ≤ alpha R * t := mul_le_mul_of_nonneg_left htlog ha₀
      _ ≤ (1 / 4 : ℝ) * t := mul_le_mul_of_nonneg_right ha₁ ht.le
      _ ≤ _ := by linarith
  have hlogt : Real.log t = -Real.log R := by simp [R, one_div, Real.log_inv]
  change alpha R * Real.log ((1 + t) / t) ≤ _
  rw [Real.log_div (show 1 + t ≠ 0 by positivity) ht.ne', hlogt]
  linarith only [hsmall, hRlog,
    show alpha R * (Real.log (1 + t) - -Real.log R) =
      alpha R * Real.log (1 + t) + alpha R * Real.log R by ring]

private theorem scaled_constant_le {t : ℝ} (ht : 0 < t) (ht32 : t ≤ 1 / 32)
    {H : Mat} (hH : ‖H‖ ≤ 1 / 16) :
    288 * (alpha (1 / t) * (Real.log 2 + geometricFactor H * Real.log ((1 + t) / t) +
      4 + (geometricFactor H - 1))) ≤ 784 := by
  let a := alpha (1 / t)
  let G := geometricFactor H
  let g : ℝ := 4096 / 2401
  obtain ⟨ha₀, ha₁⟩ := alpha_nonneg_le_quarter ht ht32
  have hbase : (7 / 8 : ℝ) ≤ 1 - 2 * ‖H‖ := by linarith
  have hbase₀ : 0 < 1 - 2 * ‖H‖ := by linarith
  have hinv := (inv_le_inv₀ hbase₀ (by norm_num : (0 : ℝ) < 7 / 8)).2 hbase
  have hG₀ : 0 ≤ G := pow_nonneg (inv_nonneg.mpr hbase₀.le) _
  have hG : G ≤ g := by
    have h := pow_le_pow_left₀ (inv_nonneg.mpr hbase₀.le) hinv 4
    change (1 - 2 * ‖H‖)⁻¹ ^ (4 : ℕ) ≤ 4096 / 2401
    norm_num at h
    rwa [inv_pow]
  have hC : a * Real.log 2 ≤ 1 / 4 := by
    have hl : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    exact (mul_le_mul_of_nonneg_left hl ha₀).trans (by simpa only [mul_one] using ha₁)
  have hL : G * (a * Real.log ((1 + t) / t)) ≤ g * (3 / 4 + 1 / 128) :=
    (mul_le_mul_of_nonneg_left (alpha_log_le ht ht32) hG₀).trans
      (mul_le_mul_of_nonneg_right hG (by norm_num))
  have h4 : a * 4 ≤ 1 := by
    change alpha (1 / t) * 4 ≤ 1
    linarith only [ha₁]
  have hU : a * (G - 1) ≤ (g - 1) / 4 := by
    calc
      _ ≤ a * (g - 1) := mul_le_mul_of_nonneg_left (sub_le_sub_right hG _) ha₀
      _ ≤ (1 / 4 : ℝ) * (g - 1) := mul_le_mul_of_nonneg_right ha₁ (by norm_num [g])
      _ = _ := by ring
  change 288 * (a * (Real.log 2 + G * Real.log ((1 + t) / t) + 4 + (G - 1))) ≤ _
  calc
    _ = 288 * (a * Real.log 2 + G * (a * Real.log ((1 + t) / t)) + a * 4 + a * (G - 1)) :=
      by ring
    _ ≤ 288 * (1 / 4 + g * (3 / 4 + 1 / 128) + 1 + (g - 1) / 4) := by linarith only [hC, hL, h4, hU]
    _ = 1880352 / 2401 := by norm_num [g]
    _ ≤ 784 := by norm_num

private theorem root_hermitian (t : ℝ) : (relativeRoot t).IsHermitian := by
  rw [Matrix.IsHermitian, relativeRoot, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  change star (scaleEntry t i.2 : ℂ) = (scaleEntry t i.2 : ℂ)
  simp

private theorem sandwich_hermitian (t : ℝ) {X : Mat} (hX : X.IsHermitian) :
    (M t X).IsHermitian := by
  rw [Matrix.IsHermitian, M, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (root_hermitian t).eq, hX.eq, mul_assoc]

private theorem smul_one_le_smul_one {a b : ℝ} (hab : a ≤ b) :
    a • (1 : Mat) ≤ b • (1 : Mat) := by
  rw [Matrix.le_iff, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul,
    Matrix.diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  intro i
  change 0 ≤ b • (1 : ℂ) - a • (1 : ℂ)
  rw [Complex.real_smul, Complex.real_smul, mul_one, mul_one, ← Complex.ofReal_sub]
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr hab)

private theorem cold_floor {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {X : Mat}
    (hX : X.IsHermitian) (hXn : ‖X‖ ≤ 1 / 8) :
    (7 * t / 8 : ℝ) • (1 : Mat) ≤ M t (1 + X) := by
  have hLower : (-(1 / 8 : ℝ)) • (1 : Mat) ≤ X := by
    apply (smul_one_le_smul_one (neg_le_neg hXn)).trans
    simpa only [Algebra.algebraMap_eq_smul_one, neg_smul] using
      IsSelfAdjoint.neg_algebraMap_norm_le_self X hX.isSelfAdjoint
  have hShift : (7 / 8 : ℝ) • (1 : Mat) ≤ 1 + X := by
    have h := add_le_add (le_refl (1 : Mat)) hLower
    have heq : (1 : Mat) + (-(1 / 8 : ℝ)) • (1 : Mat) = (7 / 8 : ℝ) • (1 : Mat) := by
      calc
        _ = (1 : ℝ) • (1 : Mat) + (-(1 / 8 : ℝ)) • (1 : Mat) := by rw [one_smul]
        _ = _ := by rw [← add_smul]; norm_num
    rwa [heq] at h
  have hCong : (7 / 8 : ℝ) • M t 1 ≤ M t (1 + X) := by
    have h := (root_hermitian t).isSelfAdjoint.conjugate_le_conjugate hShift
    simpa only [M, Matrix.mul_smul, Matrix.smul_mul] using h
  have hBase : M t (1 : Mat) =
      Matrix.diagonal (fun i : Occupation => (coldLevel t i.2 : ℂ)) := by
    rw [M, mul_one, relativeRoot, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i.2 = 0
    · simp only [scaleEntry, coldLevel, hi, if_true]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht.le]
    · simp [scaleEntry, coldLevel, hi]
  refine le_trans ?_ hCong
  rw [Matrix.le_iff, hBase, ← Matrix.diagonal_one, ← Matrix.diagonal_smul,
    ← Matrix.diagonal_smul, Matrix.diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  intro i
  change 0 ≤ (7 / 8 : ℝ) • (coldLevel t i.2 : ℂ) - (7 * t / 8 : ℝ) • (1 : ℂ)
  rw [Complex.real_smul, Complex.real_smul, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  apply Complex.zero_le_real.mpr
  have hlevel : t ≤ coldLevel t i.2 := by
    unfold coldLevel
    split
    · exact le_rfl
    · exact ht1
  linarith

private theorem physicalPlane (t : ℝ) (H K Y : Mat) (k y : ℝ) :
    E (M t (1 + (H + k • K + y • Y))) =
      E (M t (1 + H)) + k • E (M t K) + y • E (M t Y) := by
  simp only [← add_assoc, M, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    map_add, reindex_smul]

private theorem plane_hermitian {H K Y : Mat}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (hY : Y.IsHermitian) (k y : ℝ) :
    (H + k • K + y • Y).IsHermitian :=
  (hH.add (hK.smul (IsSelfAdjoint.all k))).add (hY.smul (IsSelfAdjoint.all y))

private theorem eventually_cold_floor {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {H K Y : Mat} (hH : H.IsHermitian) (hK : K.IsHermitian) (hY : Y.IsHermitian)
    (hHn : ‖H‖ ≤ 1 / 16) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      (7 * t / 8 : ℝ) • (1 : FinMat) ≤ E (M t (1 + H)) + p.1 • E (M t K) + p.2 • E (M t Y) := by
  have hcont : Continuous (fun p : ℝ × ℝ => ‖H + p.1 • K + p.2 • Y‖) := by fun_prop
  have hn : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), ‖H + p.1 • K + p.2 • Y‖ < 1 / 8 :=
    hcont.continuousAt.eventually_lt continuousAt_const (by
      simp only [zero_smul, add_zero]
      linarith)
  filter_upwards [hn] with p hp
  have h := cold_floor ht ht1 (plane_hermitian hH hK hY p.1 p.2) hp.le
  have hOne : E ((7 * t / 8 : ℝ) • (1 : Mat)) = (7 * t / 8 : ℝ) • (1 : FinMat) := by
    rw [reindex_smul, map_one]
  rw [← physicalPlane, ← hOne, Matrix.le_iff, ← map_sub]
  exact (Matrix.posSemidef_submatrix_equiv occupationBasis.symm).2 (Matrix.le_iff.mp h)

/-- The real trace of the actual cubic CFC spectral logarithm in physical coordinates. -/
def coldLog (t : ℝ) (H : Mat) : ℝ :=
  let A := M t (1 + H)
  ((3 : ℝ) • (A ^ 3 * CFC.log A)).trace.re

/-- The second derivative along the physical direction `Y`. -/
def coldLogHessian (t : ℝ) (H Y : Mat) : ℝ :=
  deriv (deriv fun y : ℝ => coldLog t (H + y • Y)) 0

private theorem trace_cubic_log_reindex (A : Mat) (hA : A.IsHermitian) :
    ((3 : ℝ) • ((E A) ^ 3 * CFC.log (E A))).trace.re =
      ((3 : ℝ) • (A ^ 3 * CFC.log A)).trace.re := by
  let F : Mat →⋆ₐ[ℝ] FinMat := (StarAlgEquiv.ofAlgEquiv
    (Matrix.reindexAlgEquiv ℝ ℂ occupationBasis) (fun _ => rfl)).toStarAlgHom
  have hMap : F (CFC.log A) = CFC.log (F A) := by
    unfold CFC.log
    exact F.map_cfc Real.log A (A.finite_real_spectrum.continuousOn _)
      F.toLinearMap.continuous_of_finiteDimensional hA.isSelfAdjoint (hA.isSelfAdjoint.map F)
  change ((3 : ℝ) • ((F A) ^ 3 * CFC.log (F A))).trace.re = _
  rw [← hMap, ← map_pow, ← map_mul, ← map_smul]
  exact congrArg Complex.re (trace_reindex occupationBasis _)

private theorem hasDerivAt_coldLogHessian {t : ℝ} (ht : 0 < t) (ht32 : t ≤ 1 / 32)
    {H K Y : Mat} (hH : H.IsHermitian) (hK : K.IsHermitian) (hY : Y.IsHermitian)
    (hHn : ‖H‖ ≤ 1 / 16) :
    ∃ d : ℝ, HasDerivAt (fun k : ℝ => coldLogHessian t (H + k • K) Y) d 0 ∧
      alpha (1 / t) * |d| ≤ 784 * ‖K‖ * weightedSq t Y := by
  have ht1 : t ≤ 1 := by linarith
  have hc : 0 < 7 * t / 8 := by positivity
  let A := E (M t (1 + H))
  let Z := E (M t K)
  let V := E (M t Y)
  let I := ∫ s in Ioi (0 : ℝ), (thirdMatrix A Z V s).trace.re
  obtain ⟨hi, hd⟩ := WuRealResolventDifferentiation.hasDerivAt_cubic_trace_log_mixed
    A Z V hc (eventually_cold_floor ht ht1 hH hK hY hHn)
  have hPlane : (fun k y : ℝ =>
      ((3 : ℝ) • ((A + k • Z + y • V) ^ 3 * CFC.log (A + k • Z + y • V))).trace.re) =
      fun k y : ℝ => coldLog t (H + k • K + y • Y) := by
    funext k y
    change ((3 : ℝ) •
      ((E (M t (1 + H)) + k • E (M t K) + y • E (M t Y)) ^ 3 *
        CFC.log (E (M t (1 + H)) + k • E (M t K) + y • E (M t Y)))).trace.re = _
    rw [← physicalPlane]
    exact trace_cubic_log_reindex _ (sandwich_hermitian t
      (Matrix.isHermitian_one.add (plane_hermitian hH hK hY k y)))
  refine ⟨3 * I, ?_, ?_⟩
  · have hPath := congrArg (fun F : ℝ → ℝ → ℝ => fun k => deriv (deriv (F k)) 0) hPlane
    change (fun k : ℝ => deriv (deriv (fun y : ℝ =>
      ((3 : ℝ) • ((A + k • Z + y • V) ^ 3 * CFC.log (A + k • Z + y • V))).trace.re)) 0) =
      (fun k : ℝ => coldLogHessian t (H + k • K) Y) at hPath
    rw [hPath] at hd
    exact hd
  · have hiBound := abs_integral_thirdMatrix_le ht ht1 (by linarith : 2 * ‖H‖ < 1) K Y hi
    obtain ⟨ha₀, _⟩ := alpha_nonneg_le_quarter ht ht32
    calc
      _ = (3 * alpha (1 / t)) * |I| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
        ring
      _ ≤ (3 * alpha (1 / t)) * ((96 * weightedSq t Y * ‖K‖) *
          (Real.log 2 + geometricFactor H * Real.log ((1 + t) / t) + 4 +
            (geometricFactor H - 1))) :=
        mul_le_mul_of_nonneg_left hiBound (mul_nonneg (by norm_num) ha₀)
      _ = (288 * (alpha (1 / t) *
          (Real.log 2 + geometricFactor H * Real.log ((1 + t) / t) + 4 +
            (geometricFactor H - 1)))) * (‖K‖ * weightedSq t Y) := by ring
      _ ≤ 784 * (‖K‖ * weightedSq t Y) :=
        mul_le_mul_of_nonneg_right (scaled_constant_le ht ht32 hHn)
          (mul_nonneg (norm_nonneg _) (weightedSq_nonneg ht.le Y))
      _ = _ := by ring

/-- The pointwise mixed derivative bound for the cold relative CFC trace log.
`weightedSq_of_isHermitian` identifies the weight with the three cold-block norms. -/
theorem mixed_derivative_bound {t : ℝ} (ht : 0 < t) (ht32 : t ≤ 1 / 32)
    {H K Y : Mat} (hH : H.IsHermitian) (hK : K.IsHermitian) (hY : Y.IsHermitian)
    (hHn : ‖H‖ ≤ 1 / 16) :
    alpha (1 / t) * |deriv (fun k : ℝ => coldLogHessian t (H + k • K) Y) 0| ≤
      784 * ‖K‖ * weightedSq t Y := by
  obtain ⟨d, hd, hb⟩ := hasDerivAt_coldLogHessian ht ht32 hH hK hY hHn
  simpa only [hd.deriv] using hb

/-- Variation of the coefficient-scaled Hessian along the segment from zero to `H`. -/
theorem hessian_variation {t : ℝ} (ht : 0 < t) (ht32 : t ≤ 1 / 32)
    {H Y : Mat} (hH : H.IsHermitian) (hY : Y.IsHermitian) (hHn : ‖H‖ ≤ 1 / 16) :
    alpha (1 / t) * |coldLogHessian t H Y - coldLogHessian t 0 Y| ≤
      784 * ‖H‖ * weightedSq t Y := by
  let a := alpha (1 / t)
  let f (u : ℝ) := a * coldLogHessian t (u • H) Y
  have hf (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ∃ d : ℝ, HasDerivAt f d u ∧ ‖d‖ ≤ 784 * ‖H‖ * weightedSq t Y := by
    have hn : ‖u • H‖ ≤ 1 / 16 := by
      rw [norm_smul, Real.norm_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (norm_nonneg H) hu.2).trans hHn
    obtain ⟨d, hd, hb⟩ := hasDerivAt_coldLogHessian ht ht32
      (hH.smul (IsSelfAdjoint.all u)) hH hY hn
    have h0 : HasDerivAt (fun k : ℝ => coldLogHessian t (u • H + k • H) Y) d (u + -u) := by
      simpa only [add_neg_cancel] using hd
    have hshift : HasDerivAt (fun v : ℝ => coldLogHessian t (v • H) Y) d u := by
      refine (h0.comp_add_const u (-u)).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
      change coldLogHessian t (v • H) Y = coldLogHessian t (u • H + (v + -u) • H) Y
      rw [← add_smul, show u + (v + -u) = v by ring]
    refine ⟨a * d, hshift.const_mul a, ?_⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (alpha_nonneg_le_quarter ht ht32).1]
    exact hb
  have h : ‖f 1 - f 0‖ ≤ (784 * ‖H‖ * weightedSq t Y) * ‖(1 : ℝ) - 0‖ :=
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (hf u hu).choose_spec.1.differentiableAt)
      (fun u hu => by
        rw [(hf u hu).choose_spec.1.deriv]
        exact (hf u hu).choose_spec.2)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  change ‖a * coldLogHessian t ((1 : ℝ) • H) Y - a * coldLogHessian t ((0 : ℝ) • H) Y‖ ≤ _ at h
  rw [one_smul, zero_smul, ← mul_sub, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (alpha_nonneg_le_quarter ht ht32).1] at h
  simpa using h

end WuColdLogHessianBound
