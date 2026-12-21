import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SlopeBalance
import Reg.Support.DependentFamily

/-! Observe the test slope. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CPECCBridge.Biplane.AffineCover

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SlopeBalance

noncomputable section

abbrev signature : Signature.{0, 0, 0, 0, 0} where
  Params := Labels
  State _ := Fin 7
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Fin 7
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ y => y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena.{0, 0, 0, 0, 0} where
  signature := signature
  Law M := ∀ (s b : Labels) (t : Fin 7) (m : ℕ), doubleCover s b →
    mass s (M.readout () s t) = m →
    (∀ c, m = 7 * copies s b t c) ∧ (m = 0 ∨ m = 7 ∨ m = 14)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let s : Labels := fun _ => 0
  let b : Labels := fun i => ⟨i.val % 7, Nat.mod_lt _ (by decide)⟩
  have h : doubleCover s b := by
    unfold doubleCover s b
    decide +kernel
  have eq := (law s b 1 14 h (by change mass s 0 = 14; unfold s; decide)).1 0
  exact (by unfold s b; decide : 14 ≠ 7 * copies s b 1 0) eq

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨(fun _ => 0), 0, 1, by change (0 : Fin 7) ≠ 1; decide⟩

def source_registration : Registration arena (type_of% (@slope_balance)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@slope_balance, rejected, rejected_law⟩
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
    (@slope_balance) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SlopeBalance.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SlopeBalance.source_registration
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
    owner := `D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SlopeBalance
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","domain","fn","arg","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SlopeBalance
