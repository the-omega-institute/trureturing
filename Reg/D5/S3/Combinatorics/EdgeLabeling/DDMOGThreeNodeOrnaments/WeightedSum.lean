import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the high-label assignment in the consecutiveness of a weighted sum. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Type (fun W => W → ℤ) (fun W => W → ℤ)

private def actual : Realization signature :=
  realize signature (fun _ _ h => h) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {V W : Type} [Fintype V] [Fintype W] {g : V → ℤ} {h : W → ℤ},
      IsConsecutiveLabeling g →
      Set.BijOn h Set.univ
        (Set.Icc ((Fintype.card V : ℤ) + 1) ((Fintype.card V : ℤ) + Fintype.card W)) →
      IsConsecutiveLabeling (joinLabels g (R.readout () W h))

private theorem zero_fails : ¬ arena.Law zero := by
  intro hall
  have hg := (edgeless_ddm 0).1
  have hh : Set.BijOn (fun i : Fin 1 => (i.val : ℤ) + 1) Set.univ
      (Set.Icc ((Fintype.card (Fin 0) : ℤ) + 1)
        ((Fintype.card (Fin 0) : ℤ) + Fintype.card (Fin 1))) := by
    simpa [IsConsecutiveLabeling] using (edgeless_ddm 1).1
  have hbad := (hall hg hh).mapsTo (Set.mem_univ (Sum.inr (0 : Fin 1)))
  change (0 : ℤ) ∈ Set.Icc 1 (Fintype.card (Fin 0 ⊕ Fin 1) : ℤ) at hbad
  exact (by decide : ¬ (1 : ℤ) ≤ 0) hbad.1

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨Fin 1, (fun _ => 1), (fun _ => 0), ?_⟩
  intro h
  exact (by decide : (1 : ℤ) ≠ 0) (congrFun h 0)

def consecutiveFamily : Registration arena (type_of% @joined_consecutive) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨joined_consecutive, zero, zero_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual zero zero_fails
  dependence := dependence

def consecutiveRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@joined_consecutive) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum.joined_consecutive
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum.consecutiveFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨consecutiveFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ h => h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum
