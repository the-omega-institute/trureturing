import D5.S1.Words.FoveatedFrontier
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S1.Words.FoveatedFrontier

open _root_.D5.S1.Words.FoveatedFrontier (Frontier frontierProjection projection_focus_iff)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev Parameters := Σ q : Nat, Σ k : Nat, Fin k → Fin (q + 1)

private abbrev frontierSignature : Signature :=
  signature Parameters (fun p => Fin p.2.1 → Fin (p.1 + 1)) (fun p => Frontier p.2.2)

private def actual : Realization frontierSignature :=
  realize frontierSignature (fun _ p word => frontierProjection p.2.2 word) (fun e => nomatch e)

private def erased : Realization frontierSignature :=
  realize frontierSignature (fun _ _ _ => .inr ()) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := frontierSignature
  Law R := ∀ {q k : Nat} (focus word : Fin k → Fin (q + 1)),
    R.readout () ⟨q, k, focus⟩ word = .inr () ↔ word = focus

private def zeroFocus : Fin 1 → Fin 2 := fun _ => 0

private def differentWord : Fin 1 → Fin 2 := fun _ => 1

private theorem different_ne_focus : differentWord ≠ zeroFocus := by
  intro h
  exact (by decide : (1 : Fin 2) ≠ 0) (congrFun h (0 : Fin 1))

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  exact different_ne_focus ((h zeroFocus differentWord).mp rfl)

private theorem actual_dependence : ObservationalDependence frontierSignature actual := by
  intro role
  refine ⟨⟨1, 1, zeroFocus⟩, differentWord, zeroFocus, ?_⟩
  intro h
  change frontierProjection zeroFocus differentWord = frontierProjection zeroFocus zeroFocus at h
  have focal := (projection_focus_iff zeroFocus zeroFocus).mpr rfl
  exact different_ne_focus ((projection_focus_iff zeroFocus differentWord).mp (h.trans focal))

def family : Registration arena (type_of% @projection_focus_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@projection_focus_iff, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@projection_focus_iff) (Realization frontierSignature) Unit Unit where
  unitName := `D5.S1.Words.FoveatedFrontier.projection_focus_iff.__information_unit
  realizationName := `Reg.D5.S1.Words.FoveatedFrontier.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize frontierSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.FoveatedFrontier
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S1.Words.FoveatedFrontier
