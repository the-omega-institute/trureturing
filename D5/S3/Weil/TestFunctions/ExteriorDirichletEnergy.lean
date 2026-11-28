/- GID: D5/S3/Weil/TestFunctions/ExteriorDirichletEnergy
   generality: I
   mirror-B: D5/B/S3/Weil/TestFunctions/ExteriorDirichletEnergy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Turn support volume into a lower bound for a radial Dirichlet energy. -/

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import OmegaBuild.Commands

/-!
A support-volume lower bound for a radial nonlocal Dirichlet form.
All integrals are nonnegative extended integrals, so singular kernels and
infinite energies remain in the statement.

The exterior-set exchange extends the power-kernel argument of Di Nezza,
Palatucci and Valdinoci, Lemma 6.1 (https://arxiv.org/abs/1104.4345),
to arbitrary antitone radial kernels.
-/

compile_only_with_mathlib

open MeasureTheory Set
open scoped NNReal ENNReal

namespace D5.S3.Weil.TestFunctions.ExteriorDirichletEnergy

noncomputable section

/-- Radial interaction between two points. -/
def radial (κ : ℝ≥0 → ℝ≥0∞) (x y : ℝ) : ℝ≥0∞ := κ ‖y - x‖₊

/-- Extended squared mass. -/
def mass (f : ℝ → ℂ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (Complex.normSq (f x))

/-- The full symmetric nonlocal Dirichlet energy. -/
def energy (κ : ℝ≥0 → ℝ≥0∞) (f : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, radial κ x y * ENNReal.ofReal (Complex.normSq (f x - f y))

/-- The full radial tail outside a centered interval. -/
def tail (κ : ℝ≥0 → ℝ≥0∞) (r : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ y in (Ioo (-(r : ℝ)) r)ᶜ, κ ‖y‖₊

private theorem complement_swap {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (S I : Set α) (hS : MeasurableSet S) (hI : MeasurableSet I)
    (hfinite : μ I ≠ ∞) (hvol : μ S ≤ μ I) (g : α → ℝ≥0∞) (c : ℝ≥0∞)
    (hin : ∀ y ∈ I, c ≤ g y) (hout : ∀ y ∉ I, g y ≤ c) :
    (∫⁻ y in Iᶜ, g y ∂μ) ≤ ∫⁻ y in Sᶜ, g y ∂μ := by
  have hQ : μ (I ∩ S) ≠ ∞ := ne_top_of_le_ne_top hfinite (measure_mono inter_subset_left)
  have hB : μ (S \ I) ≤ μ (I \ S) := by
    have hAeq : I \ S = I \ (I ∩ S) := by ext y; simp only [mem_sdiff, mem_inter_iff]; tauto
    have hBeq : S \ I = S \ (I ∩ S) := by ext y; simp only [mem_sdiff, mem_inter_iff]; tauto
    rw [hAeq, hBeq,
      measure_sdiff inter_subset_left (hI.inter hS).nullMeasurableSet hQ,
      measure_sdiff inter_subset_right (hI.inter hS).nullMeasurableSet hQ]
    exact tsub_le_tsub_right hvol _
  have hCompare : (∫⁻ y in S \ I, g y ∂μ) ≤ ∫⁻ y in I \ S, g y ∂μ := by
    calc
      _ ≤ ∫⁻ _y in S \ I, c ∂μ := setLIntegral_mono' (hS.diff hI) fun y hy => hout y hy.2
      _ = c * μ (S \ I) := setLIntegral_const _ _
      _ ≤ c * μ (I \ S) := mul_le_mul_of_nonneg_left hB zero_le
      _ = ∫⁻ _y in I \ S, c ∂μ := (setLIntegral_const _ _).symm
      _ ≤ _ := setLIntegral_mono' (hI.diff hS) fun y hy => hin y hy.1
  have hIc : Iᶜ = (S \ I) ∪ (Iᶜ \ S) := by
    ext y
    simp only [mem_compl_iff, mem_union, mem_sdiff]
    tauto
  have hSc : Sᶜ = (I \ S) ∪ (Iᶜ \ S) := by
    ext y
    simp only [mem_compl_iff, mem_union, mem_sdiff]
    tauto
  have hd1 : Disjoint (S \ I) (Iᶜ \ S) := by rw [disjoint_left]; intro y hy hz; exact hz.2 hy.1
  have hd2 : Disjoint (I \ S) (Iᶜ \ S) := by rw [disjoint_left]; intro y hy hz; exact hz.1 hy.1
  rw [hIc, hSc, lintegral_union (hI.compl.diff hS) hd1,
    lintegral_union (hI.compl.diff hS) hd2]
  exact add_le_add hCompare le_rfl

/-- No support of a prescribed length removes more radial mass than the
interval centered at the observation point. No finite kernel integral is assumed. -/
theorem radial_complement_lower (κ : ℝ≥0 → ℝ≥0∞) (hκ : Antitone κ)
    (S : Set ℝ) (hS : MeasurableSet S) (x : ℝ) (r : ℝ≥0)
    (hvol : volume S ≤ ENNReal.ofReal (2 * (r : ℝ))) :
    tail κ r ≤ ∫⁻ y in Sᶜ, radial κ x y := by
  let I := Ioo (x - r) (x + r)
  have hI : MeasurableSet I := measurableSet_Ioo
  have hIv : volume I = ENNReal.ofReal (2 * (r : ℝ)) := by
    rw [Real.volume_Ioo]; congr 1; ring
  have hcomp := complement_swap volume S I hS hI
    (by rw [hIv]; exact ENNReal.ofReal_ne_top) (hvol.trans_eq hIv.symm)
    (radial κ x) (κ r)
    (fun y hy => hκ (by
      change ‖y - x‖ ≤ (r : ℝ)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by have := hy.1; linarith, by have := hy.2; linarith⟩))
    (fun y hy => hκ (by
      change (r : ℝ) ≤ ‖y - x‖
      rw [Real.norm_eq_abs, le_abs]
      simp only [I, mem_Ioo, not_and_or, not_lt] at hy
      rcases hy with hy | hy
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)))
  have htail : (∫⁻ y in Iᶜ, radial κ x y) = tail κ r := by
    rw [← lintegral_indicator hI.compl]
    unfold tail
    rw [← lintegral_indicator measurableSet_Ioo.compl]
    have htrans := lintegral_add_left_eq_self (μ := volume)
      ((Ioo (-(r : ℝ)) r)ᶜ.indicator (fun y : ℝ => κ ‖y‖₊)) (-x)
    convert htrans using 1
    apply lintegral_congr
    intro y
    have hm : y ∈ Iᶜ ↔ -x + y ∈ (Ioo (-(r : ℝ)) r)ᶜ := by
      simp only [I, mem_compl_iff, mem_Ioo]
      constructor <;> intro h <;> contrapose! h <;>
        constructor <;> linarith [h.1, h.2]
    by_cases hy : y ∈ Iᶜ
    · rw [indicator_of_mem hy, indicator_of_mem (hm.mp hy)]
      unfold radial
      congr 2
      ring
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (hm.mpr h))]
  rwa [htail] at hcomp

private theorem normSq_sub_swap (z w : ℂ) : Complex.normSq (z - w) = Complex.normSq (w - z) := by
  rw [← Complex.normSq_neg, neg_sub]

/-- Both cross sectors contribute: the energy dominates twice the source
mass weighted by its actual exterior potential. -/
theorem twice_exterior_le_energy (κ : ℝ≥0 → ℝ≥0∞) (hκ : Measurable κ)
    (f : ℝ → ℂ) (hf : Measurable f) (S : Set ℝ) (hS : MeasurableSet S)
    (hsupp : ∀ x ∉ S, f x = 0) :
    2 * (∫⁻ x in S, ENNReal.ofReal (Complex.normSq (f x)) *
      ∫⁻ y in Sᶜ, radial κ x y) ≤ energy κ f := by
  let F : ℝ → ℝ → ℝ≥0∞ := fun x y =>
    radial κ x y * ENNReal.ofReal (Complex.normSq (f x - f y))
  have hFm : Measurable (Function.uncurry F) := by
    dsimp [F, radial, Function.uncurry]
    exact (hκ.comp (measurable_snd.sub measurable_fst).nnnorm).mul
      ((Complex.continuous_normSq.measurable.comp ((hf.comp measurable_fst).sub
        (hf.comp measurable_snd))).ennreal_ofReal)
  have hSym (x y : ℝ) : F x y = F y x := by
    dsimp only [F, radial]
    rw [show ‖y - x‖₊ = ‖x - y‖₊ from Subtype.ext (norm_sub_rev y x),
      normSq_sub_swap (f x) (f y)]
  have hCross : (∫⁻ x in Sᶜ, ∫⁻ y in S, F x y) = ∫⁻ x in S, ∫⁻ y in Sᶜ, F x y := by
    rw [lintegral_lintegral_swap hFm.aemeasurable]
    apply lintegral_congr
    intro x
    apply lintegral_congr
    intro y
    exact hSym y x
  have hbound : (∫⁻ x in S, ∫⁻ y in Sᶜ, F x y) +
      (∫⁻ x in Sᶜ, ∫⁻ y in S, F x y) ≤ energy κ f := by
    unfold energy
    rw [← lintegral_add_compl (fun x => ∫⁻ y, F x y) hS]
    apply add_le_add
    · exact lintegral_mono fun x => setLIntegral_le_lintegral _ _
    · exact lintegral_mono fun x => setLIntegral_le_lintegral _ _
  rw [hCross, ← two_mul] at hbound
  have hvalue : (∫⁻ x in S, ∫⁻ y in Sᶜ, F x y) =
      ∫⁻ x in S, ENNReal.ofReal (Complex.normSq (f x)) * ∫⁻ y in Sᶜ, radial κ x y := by
    apply lintegral_congr
    intro x
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun hS.compl
    intro y hy
    simp [F, hsupp y hy, mul_comm]
  rwa [hvalue] at hbound

/-- A support-volume constraint gives a uniform energy floor for every
measurable complex source and every antitone radial kernel. -/
theorem radial_energy_lower (κ : ℝ≥0 → ℝ≥0∞) (hκ : Antitone κ)
    (f : ℝ → ℂ) (hf : Measurable f) (S : Set ℝ) (hS : MeasurableSet S)
    (hsupp : ∀ x ∉ S, f x = 0) (r : ℝ≥0)
    (hvol : volume S ≤ ENNReal.ofReal (2 * (r : ℝ))) :
    2 * (tail κ r * mass f) ≤ energy κ f := by
  have hm : Measurable (fun x => ENNReal.ofReal (Complex.normSq (f x))) :=
    (Complex.continuous_normSq.measurable.comp hf).ennreal_ofReal
  have hmass : (∫⁻ x in S, ENNReal.ofReal (Complex.normSq (f x))) = mass f := by
    unfold mass
    rw [← lintegral_indicator hS]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx, hsupp x hx]
  calc
    _ = 2 * (∫⁻ x in S, ENNReal.ofReal (Complex.normSq (f x)) * tail κ r) := by
      rw [lintegral_mul_const (tail κ r) hm, hmass, mul_comm (mass f)]
    _ ≤ 2 * (∫⁻ x in S, ENNReal.ofReal (Complex.normSq (f x)) *
        ∫⁻ y in Sᶜ, radial κ x y) := by
      exact mul_le_mul_of_nonneg_left
        (lintegral_mono fun x => mul_le_mul_of_nonneg_left
          (radial_complement_lower κ hκ S hS x r hvol) zero_le) zero_le
    _ ≤ _ := twice_exterior_le_energy κ hκ.measurable f hf S hS hsupp

end
#print axioms radial_complement_lower
#print axioms twice_exterior_le_energy
#print axioms radial_energy_lower

end D5.S3.Weil.TestFunctions.ExteriorDirichletEnergy
