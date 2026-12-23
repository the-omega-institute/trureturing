import D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Typed source-bound observations for the local realization criterion and its cube application. -/

namespace Reg.D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality

open _root_.D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

namespace Radius

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => Voxel → Set Voxel)

def actual : Realization signature := realize signature (fun _ _ r => sensing r) (fun e => nomatch e)

private def rejected : Realization signature := realize signature (fun _ _ _ => sensing 4) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ r : ℕ, (∃ T : State → State, Local (R.readout () () r) T ∧ Commutes T) ↔ 4 ≤ r

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  exact (by decide : ¬ (4 : ℕ) ≤ 0) ((h 0).mp ((radius_iff 4).mpr (by decide)))

def family : Registration arena (type_of% @radius_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@radius_iff, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := by
    intro i
    refine ⟨(), 0, 4, ?_⟩
    intro h
    let p : Voxel := (fun _ => false, fun _ => false)
    let q : Voxel := (fun _ => false, fun k => decide (k = 0))
    have h' : sensing 0 p = sensing 4 p := congrFun h p
    have h4 : q ∈ sensing 4 p := by
      change voxelDist p q ≤ 4
      decide
    have h0 : q ∉ sensing 0 p := by
      change ¬ voxelDist p q ≤ 0
      decide
    exact h0 (h' ▸ h4)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@radius_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality.radius_iff.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality.Radius.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => sensing r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Radius

namespace Canonical

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ (fun _ => State) (fun _ => State)

def actual : Realization signature := realize signature (fun _ r x => rule r x) (fun e => nomatch e)

private def rejected : Realization signature := realize signature (fun _ _ _ _ => false) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {r : ℕ}, 4 ≤ r →
    Local (sensing r) (rule r) ∧ Commutes (rule r) ∧
      (∀ x y, (∀ q, x q = true → y q = true) →
        ∀ p, rule r x p = true → R.readout () r y p = true) ∧
      (∀ p, rule r (fun _ => false) p = false ∧ rule r (fun _ => true) p = true) ∧
      (∀ axes s x p, rule r (x ∘ signedVoxel axes s) p = rule r x (signedVoxel axes s p))

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  let p : Voxel := (fun _ => false, fun _ => false)
  have hp := ((canonical_rule (r := 4) (by decide)).2.2.2.1 p).2
  exact Bool.false_ne_true ((h (r := 4) (by decide)).2.2.1
    (fun _ => true) (fun _ => true) (fun _ _ => rfl) p hp)

def family : Registration arena (type_of% @canonical_rule) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@canonical_rule, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := by
    intro i
    refine ⟨4, fun _ => false, fun _ => true, ?_⟩
    intro h
    let p : Voxel := (fun _ => false, fun _ => false)
    have hh := congrFun h p
    have hp := (canonical_rule (r := 4) (by decide)).2.2.2.1 p
    exact Bool.false_ne_true (hp.1.symm.trans (hh.trans hp.2))

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@canonical_rule) (Realization signature) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality.canonical_rule.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality.Canonical.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ r x => rule r x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "fn", "arg", "body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Canonical
end
end Reg.D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality
