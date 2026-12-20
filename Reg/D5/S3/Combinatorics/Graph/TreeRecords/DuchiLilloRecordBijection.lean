import D5.S3.Combinatorics.Graph.TreeRecords.DuchiLilloRecordBijection
import Mathlib.Data.Fin.Tuple.Reflection
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.TreeRecords.DuchiLilloRecordBijection

open DuchiLillo Function LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

private abbrev targetSignature :=
  signature ℕ (fun n => Tree (n + 1)) (fun n => Label (n + 1))

private def actual : Realization targetSignature :=
  realize targetSignature (fun _ n T => T.parent (Fin.last (n + 1))) (fun e => nomatch e)

private def zero : Realization targetSignature :=
  realize targetSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev law (R : Realization targetSignature) : Prop :=
  ∀ {n : ℕ} (T : Tree (n + 1)),
    T.graph.Adj (Fin.last (n + 1)) 0 ↔ R.readout () n T = 0

private abbrev arena : Arena := ⟨targetSignature, law⟩

private def chainParent : Label 2 → Label 2 := ![0, 0, 1]

private def chain : Tree 2 :=
  ⟨chainParent, by decide, fun x => ⟨2, by
    have paths : ∀ v : Label 2, chainParent^[2] v = 0 := by decide
    exact paths x⟩⟩

private def star : Tree 2 :=
  ⟨fun _ => 0, rfl, fun _ => ⟨1, rfl⟩⟩

private theorem rejected : ¬ law zero := by
  intro h
  have bad := (GraphTree.largest_adj_root_iff chain).mp ((h chain).mpr rfl)
  exact (by decide : chain.parent (Fin.last 2) ≠ 0) bad

private theorem dependence : ObservationalDependence targetSignature actual := by
  intro i
  cases i
  exact ⟨1, chain, star, by decide⟩

def targetFamily : Registration arena (type_of% @GraphTree.largest_adj_root_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@GraphTree.largest_adj_root_iff, zero, rejected⟩
  sensitivity := sensitivity law actual zero rejected
  dependence := dependence

def targetAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@GraphTree.largest_adj_root_iff) (Realization targetSignature) Unit Unit where
  unitName := .str ``GraphTree.largest_adj_root_iff "__information_unit"
  realizationName := ``targetFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨targetFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize targetSignature (fun _ n T => T.parent (Fin.last (n + 1)))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.TreeRecords.DuchiLilloRecordBijection
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.TreeRecords.DuchiLilloRecordBijection
