import D5.S1.Digit.WordCutCount
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S1.Digit.WordCutCount

open _root_.D5.S1.Digit.WordCutCount
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(),0,1,?_⟩
  change (0 : ℕ) ≠ 1
  decide

private abbrev cutArena : Arena where
  signature := signature
  Law R := ∀ (B N w : ℕ), w < B ^ N →
    (∀ c d : ℕ, c < d → d ≤ N →
      (cut B N w c = cut B N w d ↔ d ≤ N - (Nat.digits B w).length)) ∧
    ((Finset.range (N + 1)).image (cut B N w)).card =
      (Nat.digits B (R.readout () () w)).length + 1 ∧
    (1 ≤ N → (Set.InjOn (cut B N w) (Finset.range (N + 1)) ↔ B ^ (N - 1) ≤ w))

private theorem cut_rejected : ¬ cutArena.Law zero := by
  intro h
  have h1 : ((Finset.range (1 + 1)).image (cut 2 1 1)).card = (Nat.digits 2 0).length + 1 :=
    (h 2 1 1 (by decide)).2.1
  revert h1
  decide

def cutFamily : Registration cutArena (type_of% @cut_coincidences_and_count) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cut_coincidences_and_count,zero,cut_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ cut_rejected
  dependence := depends

def cutRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cut_coincidences_and_count) (Realization signature) Unit Unit where
  unitName := `D5.S1.Digit.WordCutCount.cut_coincidences_and_count.__information_unit
  realizationName := `Reg.D5.S1.Digit.WordCutCount.cutFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cutArena⟩
  objectArena := .source ⟨cutArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cutArena ⟨cutFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Digit.WordCutCount
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S1.Digit.WordCutCount
