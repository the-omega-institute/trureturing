import D5.S3.Analysis.CentralSecondDifference
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registration of the weighted Hankel integral as an observation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped Interval BigOperators

namespace Reg.D5.S3.Analysis.CentralSecondDifference

open _root_.D5.S3.Analysis.CentralSecondDifference
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

noncomputable section

private abbrev Input := (Σ ι : Type u, Finset ι × (ι → ℕ) × (ι → ℝ)) × ℝ × ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Input.{u}) (fun _ => ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ _ s => ∫ t in s.2.1 - s.2.2..s.2.1 + s.2.2,
    (s.2.2 - |t - s.2.1|) * (t⁻¹)^3 *
      (∑ i ∈ s.1.2.1, s.1.2.2.2 i * (t⁻¹)^(s.1.2.2.1 i))^2) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ (x h : ℝ), 0 ≤ h → h < x →
    ∀ {ι : Type u} (I : Finset ι) (k : ι → ℕ) (c : ι → ℝ),
      let readout := R.readout () () (⟨ι, I, k, c⟩, x, h)
      (∑ i ∈ I, ∑ j ∈ I, c i * c j * moment x h (k i + k j)) = readout ∧ 0 ≤ readout

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro law
  let i : ULift.{u} Unit := ⟨()⟩
  have bad := (law 2 1 zero_le_one (by norm_num) {i} (fun _ => 0) (fun _ => 1)).1
  norm_num [moment, erased, realize, zpow_neg] at bad

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  let i : ULift.{u} Unit := ⟨()⟩
  let data : Σ ι : Type u, Finset ι × (ι → ℕ) × (ι → ℝ) :=
    ⟨ULift.{u} Unit, {i}, fun _ => 0, fun _ => 1⟩
  refine ⟨(), (data, 2, 1), (data, 2, 0), ?_⟩
  intro heq
  simp only [actual, realize, sub_zero, add_zero, intervalIntegral.integral_same] at heq
  have checked := (hankel_integral 2 1 zero_le_one (by norm_num)
    {i} (fun _ => 0) (fun _ => 1)).1
  rw [heq] at checked
  norm_num [data, moment, zpow_neg] at checked

def source : Registration arena.{u} (type_of% @hankel_integral.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@hankel_integral.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hankel_integral.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analysis.CentralSecondDifference.hankel_integral.__information_unit
  realizationName := `Reg.D5.S3.Analysis.CentralSecondDifference.source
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

end Reg.D5.S3.Analysis.CentralSecondDifference
