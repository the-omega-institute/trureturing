import D5.S1.Words.ThueMorseLikeCofiniteSumsets
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S1.Words.ThueMorseLikeCofiniteSumsets

open _root_.D5.S1.Words.ThueMorseLikeCofiniteSumsets
open _root_.D5.S1.Words.ThueMorseLikeCofiniteSumsets.Source
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ k => U k (3 * k)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (_hn : R.readout () () k ≤ n) (c : Bool),
    ∃ a b : ℕ, a + b = n ∧ sourceColour hk a = c ∧ sourceColour hk b = c ∧
      0 < a ∧ 0 < b

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨a, b, hab, _, _, ha, hb⟩ := law (k := 2) (by decide) 0 (by decide) false
  omega

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro ⟨⟩
  refine ⟨(), 2, 3, ?_⟩
  change U 2 6 ≠ U 3 9
  decide +kernel

def sourceRegistration : Registration arena (type_of% @cofinite_sumsets) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cofinite_sumsets, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@cofinite_sumsets) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S1.Words.ThueMorseLikeCofiniteSumsets.unit
  realizationName := `Reg.D5.S1.Words.ThueMorseLikeCofiniteSumsets.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => U k (3 * k)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.ThueMorseLikeCofiniteSumsets
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S1.Words.ThueMorseLikeCofiniteSumsets
