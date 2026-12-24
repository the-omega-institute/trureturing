import LeanInformationAuditInterface.Contract.Registration
import D5.S1.Words.Complexity.ThueMorsePeriodSets
import Reg.Support.DependentFamily

/-! Observe the factor length in the period-set bound. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S1.Words.Complexity.ThueMorsePeriodSets Filter

namespace Reg.D5.S1.Words.Complexity.ThueMorsePeriodSets

noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := Nat
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Nat
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ y => y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law O := (∀ k n : Nat, 4 ^ k ≤ n → k + 1 ≤ rho (O.readout () () n)) ∧
    Tendsto rho atTop atTop

private theorem rejected_law : ¬ arena.Law rejected := by
  classical
  intro law
  have h : 2 ≤ rho 0 := law.1 1 4 (by decide)
  have upper : rho 0 ≤ 1 := by
    unfold rho family
    apply le_trans (Finset.card_le_card (Finset.filter_subset _ _))
    simp
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨(),0,1,(by decide : (0 : Nat) ≠ 1)⟩

def source_registration : Registration arena (type_of% (@period_set_divergence)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@period_set_divergence, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j hj
        exact (hj (@Subsingleton.elim Unit _ j i)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@period_set_divergence) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S1.Words.Complexity.ThueMorsePeriodSets.unit
  realizationName :=
    `Reg.D5.S1.Words.Complexity.ThueMorsePeriodSets.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ F => F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.Complexity.ThueMorsePeriodSets
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn","arg","body","body","body","arg","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S1.Words.Complexity.ThueMorsePeriodSets
