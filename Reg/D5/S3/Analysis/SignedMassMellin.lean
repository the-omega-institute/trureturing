import D5.S3.Analysis.SignedMassMellin
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Reg.Support.UniverseSingleReadout

/-! Registration of the unit-threshold Mellin integral as an observation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open _root_.D5.S3.Analysis.SignedMassMellin
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

namespace Reg.D5.S3.Analysis.SignedMassMellin

universe u

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (ℝ → ℝ) (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ r p => normalization r p) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ι : Type u} (I : Finset ι) (r : ℝ → ℝ) (p : ℝ)
    (x c : ι → ℝ), 0 < p → (∀ i ∈ I, 0 ≤ x i) → r 0 = 0 →
    IntegrableOn (weightedProfile r p 1) (Ioi (0 : ℝ)) →
    let w := fun s => ∑ i ∈ I, c i * r (x i / s)
    let F := fun s : ℝ => s ^ (p - 1) * w s
    IntegrableOn F (Ioi (0 : ℝ)) ∧
      (∫ s in Ioi (0 : ℝ), F s) = R.readout () r p * (∑ i ∈ I, c i * x i ^ p) ∧
      (ContinuousOn w (Ioi (0 : ℝ)) → (∀ s > 0, 0 ≤ w s) →
        (∃ s > 0, 0 < w s) → 0 < R.readout () r p → 0 < ∑ i ∈ I, c i * x i ^ p)

private def stepProfile : ℝ → ℝ := (Ioi (1 : ℝ)).indicator (fun _ => 1)

private theorem step_zero : stepProfile 0 = 0 := by simp [stepProfile]

private theorem step_weighted : weightedProfile stepProfile 1 1 =
    (Ioo (0 : ℝ) 1).indicator (fun _ => 1) := by
  -- Only the positive half-line is used in the normalization.
  funext s
  by_cases hs : 0 < s
  · have hdiv : 1 < s⁻¹ ↔ s < 1 := by rw [← one_div, lt_div_iff₀ hs, one_mul]
    by_cases ht : s < 1
    · simp [weightedProfile, stepProfile, indicator_of_mem, hs, ht, hdiv]
    · simp [weightedProfile, stepProfile, indicator_of_notMem, hs, ht, hdiv]
  · have hdiv : ¬ 1 < s⁻¹ := by
      rw [← one_div]
      exact not_lt.mpr ((div_nonpos_of_nonneg_of_nonpos zero_le_one
      (le_of_not_gt hs)).trans zero_le_one)
    simp [weightedProfile, stepProfile, indicator_of_notMem, hs, hdiv]

private theorem step_integrable :
    IntegrableOn (weightedProfile stepProfile 1 1) (Ioi (0 : ℝ)) := by
  rw [step_weighted]
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (0 : ℝ) 1) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  exact (hc.integrable_indicator measurableSet_Ioo).integrableOn

private theorem step_normalization : normalization stepProfile 1 = 1 := by
  rw [normalization, step_weighted, setIntegral_indicator measurableSet_Ioo]
  have hs : Ioi (0 : ℝ) ∩ Ioo 0 1 = Ioo 0 1 := inter_eq_right.mpr fun _ h => h.1
  rw [hs]
  simp [Measure.real, Real.volume_Ioo]

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  let i : ULift.{u} Unit := ⟨()⟩
  have bad := (h {i} stepProfile 1 (fun _ => 1) (fun _ => 1)
    one_pos (fun _ _ => zero_le_one) step_zero step_integrable).2.1
  have he : normalization stepProfile 1 = 0 := by
    simpa [normalization, weightedProfile, erased, realize] using bad
  exact one_ne_zero (step_normalization.symm.trans he)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨stepProfile, 1, 2, ?_⟩
  change normalization stepProfile 1 ≠ normalization stepProfile 2
  rw [step_normalization]
  have hw : EqOn (weightedProfile stepProfile 2 1)
      ((Ioo (0 : ℝ) 1).indicator (fun s => s)) (Ioi (0 : ℝ)) := by
    intro s hs
    have h := congrFun step_weighted s
    simp only [weightedProfile, sub_self, Real.rpow_zero, one_mul] at h
    change s ^ ((2 : ℝ) - 1) * stepProfile (1 / s) = (Ioo (0 : ℝ) 1).indicator id s
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, h]
    by_cases hm : s ∈ Ioo (0 : ℝ) 1 <;> simp [hm]
  rw [normalization, setIntegral_congr_fun measurableSet_Ioi hw,
    setIntegral_indicator measurableSet_Ioo]
  have hs : Ioi (0 : ℝ) ∩ Ioo 0 1 = Ioo 0 1 := inter_eq_right.mpr fun _ h => h.1
  rw [hs, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  norm_num [integral_id]

def source : Registration arena.{u} (type_of% @signed_mass_mellin.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signed_mass_mellin.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_mass_mellin.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analysis.SignedMassMellin.signed_mass_mellin.__information_unit
  realizationName := `Reg.D5.S3.Analysis.SignedMassMellin.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analysis.SignedMassMellin
