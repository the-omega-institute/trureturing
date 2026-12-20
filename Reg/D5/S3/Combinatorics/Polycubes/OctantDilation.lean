import D5.S3.Combinatorics.Polycubes.OctantDilation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Polycubes.OctantDilation

open _root_.OctantDilation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : Nat, Octant)
    (fun _ => Octant) (fun _ => Nat)

private def actual : Realization signature :=
  realize signature (fun _ p v => blockCost p.1 p.2 v) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (width : Nat), 0 < width → ∀ (source : Octant → Prop) (n : Nat) (u : Octant),
    (∀ p, inBlock width u p → reached width source n p) ↔
      ∃ v, source v ∧ R.readout () ⟨width, u⟩ v ≤ n

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let u : Octant := (false, false, false)
  have lit : ∀ p, inBlock 1 u p → reached 1 (fun v => v = u) 0 p :=
    (coarsen_reached_iff 1 (by decide) _ 0 u).mpr ⟨u, rfl, by decide⟩
  obtain ⟨_, _, impossible⟩ := (h 1 (by decide) (fun v => v = u) 0 u).mp lit
  exact (by decide : ¬ (1 : Nat) ≤ 0) impossible

def family : Registration arena (type_of% coarsen_reached_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨coarsen_reached_iff, erased, erased_fails⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro _
    let u : Octant := (false, false, false)
    refine ⟨⟨1, u⟩, u, (true, false, false), ?_⟩
    change blockCost 1 u u ≠ blockCost 1 u (true, false, false)
    decide

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      coarsen_reached_iff (Realization signature) Unit Unit where
  unitName := `OctantDilation.coarsen_reached_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.OctantDilation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p v => blockCost p.1 p.2 v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.OctantDilation
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.OctantDilation
