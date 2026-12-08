import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.RationalPreparation.RationalCHSHCutoff

set_option autoImplicit false
noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.RationalPreparation.RationalCHSHCutoff (positivePrimitive sharp_rational_chsh_cutoff squaredCHSH)
open _root_.D5.S3.Quantum.AURICOmega.RationalPreparation.RationalCHSHCutoff (cutoffRung cutoffRung_spec cutoffValue height height_succ params)

namespace Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.RationalCHSHCutoff

abbrev cutoffSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℤ) (fun _ => ℝ)

def cutoffActual : Realization cutoffSignature :=
  realize cutoffSignature (fun _ _ C => cutoffValue C) (fun e => nomatch e)

def cutoffRejected : Realization cutoffSignature :=
  realize cutoffSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev cutoffArena : Arena where
  signature := cutoffSignature
  Law model := ∀ (C : ℤ) (_ : 5 ≤ C),
    IsGreatest {s : ℝ | ∃ a b c : ℤ,
      positivePrimitive a b c ∧ c ≤ C ∧ squaredCHSH a b c = s} (model.readout () () C)

private theorem cutoffRung_of_interval (C : ℤ) (k : ℕ) (hC : 5 ≤ C)
    (hlo : height k ≤ C) (hhi : C < height (k + 1)) : cutoffRung C = k := by
  have strictlyIncreasing : StrictMono height := strictMono_nat_of_lt_succ height_succ
  obtain ⟨hl, hh⟩ := cutoffRung_spec C hC
  apply le_antisymm
  · by_contra! h
    have hk : k + 1 ≤ cutoffRung C := by omega
    exact (not_lt_of_ge ((strictlyIncreasing.monotone hk).trans hl)) hhi
  · by_contra! h
    have hk : cutoffRung C + 1 ≤ k := by omega
    exact (not_lt_of_ge ((strictlyIncreasing.monotone hk).trans hlo)) hh

private theorem cutoffValue_five : cutoffValue 5 = 196 / 25 := by
  have h : cutoffRung 5 = 0 := cutoffRung_of_interval 5 0 (by norm_num)
    (by norm_num [height, params]) (by norm_num [height, params])
  norm_num [cutoffValue, h, height, params]

private theorem cutoffValue_twentyNine : cutoffValue 29 = 6724 / 841 := by
  have h : cutoffRung 29 = 1 := cutoffRung_of_interval 29 1 (by norm_num)
    (by norm_num [height, params]) (by norm_num [height, params])
  norm_num [cutoffValue, h, height, params]

private theorem cutoffRejectedLaw : ¬ cutoffArena.Law cutoffRejected := by
  intro h
  have hz := (h 5 le_rfl).unique (sharp_rational_chsh_cutoff 5 le_rfl)
  change (0 : ℝ) = cutoffValue 5 at hz
  norm_num [cutoffValue_five] at hz

private theorem cutoffDependence : ObservationalDependence cutoffSignature cutoffActual := by
  intro role
  refine ⟨(), 5, 29, ?_⟩
  change cutoffValue 5 ≠ cutoffValue 29
  rw [cutoffValue_five, cutoffValue_twentyNine]
  norm_num

def cutoffSource : Registration cutoffArena (type_of% @sharp_rational_chsh_cutoff) where
  actual := cutoffActual
  bridge := Iff.rfl
  variation := ⟨@sharp_rational_chsh_cutoff, cutoffRejected, cutoffRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity cutoffArena.Law
    cutoffActual cutoffRejected cutoffRejectedLaw
  dependence := cutoffDependence

def cutoffRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sharp_rational_chsh_cutoff) (Realization cutoffSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.RationalCHSHCutoff.cutoffUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.RationalCHSHCutoff.cutoffSource
  realizationSource := none
  generated := false
  arena := .source ⟨cutoffArena⟩
  objectArena := .source ⟨cutoffArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cutoffArena ⟨cutoffSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cutoffSignature (fun _ _ C => cutoffValue C) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalPreparation.RationalCHSHCutoff
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.RationalCHSHCutoff
