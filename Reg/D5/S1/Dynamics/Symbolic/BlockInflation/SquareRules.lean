import D5.S1.Dynamics.Symbolic.BlockInflation.SquareRules
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the rule of a table on four cells. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S1.Dynamics.Symbolic.BlockInflation.SquareRules

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.SquareRules

private theorem scaleLaw_id (b : ℕ) : ScaleLaw (fun x : (Fin 2 → ℤ) → Bool => x) b := fun x => by
  rw [show (fun x : (Fin 2 → ℤ) → Bool => x) = id from rfl, Function.iterate_id]
  rfl

private theorem squareRule_ne : squareRule (fun _ _ _ _ => false) ≠
    squareRule fun _ _ _ _ => true := fun h =>
  Bool.false_ne_true (congrFun (congrFun h fun _ => false) 0)

namespace Tables

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => SquareTable) (fun _ => ((Fin 2 → ℤ) → Bool) → (Fin 2 → ℤ) → Bool)

private noncomputable def actual : Realization signature :=
  realize signature
    (fun _ _ g => squareRule g)
    (fun e => nomatch e)

/-- Every table is given the identity as its rule. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ x => x) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ g : SquareTable,
    [ScaleLaw (T.readout () () g) 2 ∧ ScaleLaw (T.readout () () g) 3,
      ∀ b, 1 ≤ b → ScaleLaw (T.readout () () g) b, g ∈ exactTables].TFAE

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h := (law fun a b _ _ => a ^^ b).out 1 3
  exact absurd (h.1 ⟨scaleLaw_id 2, scaleLaw_id 3⟩) (by decide)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨(), (fun _ _ _ _ => false : SquareTable), (fun _ _ _ _ => true : SquareTable),
    squareRule_ne⟩

noncomputable def source : Registration arena (type_of% @squareRule_tfae) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@squareRule_tfae, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@squareRule_tfae)
    (Realization signature) Unit Unit where
  unitName := .str ``squareRule_tfae "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature
      (fun _ _ g => squareRule g)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.SquareRules
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Tables

namespace Count

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => SquareTable) (fun _ => ((Fin 2 → ℤ) → Bool) → (Fin 2 → ℤ) → Bool)

private noncomputable def actual : Realization signature :=
  realize signature
    (fun _ _ g => squareRule g)
    (fun e => nomatch e)

/-- Every table is given the identity as its rule. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ x => x) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := {F : ((Fin 2 → ℤ) → Bool) → (Fin 2 → ℤ) → Bool |
    ∃ g, F = T.readout () () g ∧ ScaleLaw F 2 ∧ ScaleLaw F 3}.ncard = 24

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h := Set.ncard_le_ncard (t := {fun x : (Fin 2 → ℤ) → Bool => x})
    (fun F ⟨_, hF, _⟩ => hF : {F : ((Fin 2 → ℤ) → Bool) → (Fin 2 → ℤ) → Bool |
      ∃ g, F = rejected.readout () () g ∧ ScaleLaw F 2 ∧ ScaleLaw F 3} ⊆ _)
  rw [Set.ncard_singleton] at h
  exact absurd (law.symm.trans_le h) (by norm_num)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨(), (fun _ _ _ _ => false : SquareTable), (fun _ _ _ _ => true : SquareTable),
    squareRule_ne⟩

noncomputable def source : Registration arena (type_of% @ncard_squareRule_scaleLaw) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ncard_squareRule_scaleLaw, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ncard_squareRule_scaleLaw)
    (Realization signature) Unit Unit where
  unitName := .str ``ncard_squareRule_scaleLaw "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature
      (fun _ _ g => squareRule g)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.SquareRules
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "fn", "arg", "arg", "arg", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Count

end Reg.D5.S1.Dynamics.Symbolic.BlockInflation.SquareRules
