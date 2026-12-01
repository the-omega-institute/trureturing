import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Tomography.FourClockSharing

namespace Reg.D5.S3.Observer.Tomography.FourClockSharing
open LeanInformationAudit
open _root_.D5.S3.Observer.Tomography.FourClockSharing
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.SingleDependentReadout (signature sensitivity)

abbrev Palette := Fin 3 → ℝ
abbrev Mixture := Sharing → ℝ
abbrev WordTable := Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ
abbrev sig := signature Palette (fun _ => Mixture) (fun _ => WordTable)

noncomputable def actual : Realization sig :=
  realize sig (fun _ p m => wordLaw p m) (fun e => nomatch e)
noncomputable def erased : Realization sig :=
  realize sig (fun _ _ _ => fun _ _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law r := ∀ (p : Palette) (_ : ∀ i, p i ≠ 0) (_ : p 0 ≠ p 1 ∨ p 0 ≠ p 2),
    Function.Injective (r.readout () p) ∧ (uniformKernel ≠ (fun _ => 0) ∧
      wordLaw (fun _ => 1/3) uniformKernel = wordLaw (fun _ => 1/3) (fun _ => 0))

private def palette (i : Fin 3) : ℝ := if i=0 then 2 else 1

private theorem erased_law : ¬ arena.Law erased := by
  intro h
  have inj := (h palette (fun i => by unfold palette; split <;> norm_num)
    (Or.inl (by norm_num [palette]))).1
  have he : (fun _ : Sharing => (0:ℝ)) = (fun _ : Sharing => (1:ℝ)) := inj rfl
  exact zero_ne_one (congrFun he .all)

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨fun _ => 1, fun _ => 0, fun _ => 1, ?_⟩
  intro e
  have he := congrFun (congrFun (congrFun (congrFun e 0) 0) 0) 0
  norm_num [actual,realize,wordLaw,likelihood] at he

noncomputable def source_registration : Registration arena (type_of% @calibrated_sharing) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨calibrated_sharing, erased, erased_law⟩
  sensitivity := sensitivity _ actual erased erased_law
  dependence := dependence

noncomputable def calibrated_sharing_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@calibrated_sharing) (Realization sig) Type Unit where
  unitName := `D5.S3.Observer.Tomography.FourClockSharing.calibrated_sharing.__information_unit
  realizationName := `Reg.D5.S3.Observer.Tomography.FourClockSharing.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Tomography.FourClockSharing
    definition := none
    coordinates := #[0]
    readouts := #[{ path := #["body","body","body","fn","arg","arg"]
                    stateBinder := 0
                    functionOperand := true
                    stateOperand := none
                    booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Tomography.FourClockSharing
