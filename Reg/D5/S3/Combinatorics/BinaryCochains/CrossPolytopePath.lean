import D5.S3.Combinatorics.BinaryCochains.CrossPolytopePath
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the last vertex in the statement on opposite tetrahedra. The rejected realization
replaces it by the bit one in the list of defects. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Combinatorics.BinaryCochains.CrossPolytopePath

open _root_.D5.S3.Combinatorics.BinaryCochains.CrossPolytopePath
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega.BinaryCochain (Antipodal4 Edge4 crossing4 curl4 d2 defects4 weight4)

noncomputable section

namespace OppositeTetrahedraNeedFour

private abbrev sig : Signature := signature Unit (fun _ => Bool) (fun _ => Bool)

private def actual : Realization sig :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- The last vertex of the tetrahedron is replaced by the bit one in the list of defects. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => true) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ x y z t : Omega.Bool,
      Omega.And (Omega.Eq (weight4 (crossing4 x y z t)) Omega.Nat.zero.succ.succ.succ.succ)
        (Omega.And (Omega.Eq (defects4 (crossing4 x y z t)) Omega.Nat.zero.succ.succ)
          (Omega.And
            (∀ a b c d, Omega.Iff (Omega.Eq (d2 (crossing4 x y z t) a b c d) Omega.Bool.true)
              (Antipodal4 x y z (R.readout () () t) a b c d))
            (∀ e : Edge4 Omega.Bool Omega.Bool Omega.Bool Omega.Bool,
              Omega.Nat.le Omega.Nat.zero.succ.succ.succ.succ
                (weight4 ((crossing4 x y z t).add (curl4 e))))))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  Bool.noConfusion (show false = true from
    ((h true true true false).2.2.1 true true true true).2 (Or.inl ⟨rfl, rfl, rfl, rfl⟩))

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), false, true, Bool.noConfusion⟩

def source : Registration arena (type_of% @opposite_tetrahedra_need_four) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@opposite_tetrahedra_need_four, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@opposite_tetrahedra_need_four) (Realization sig) Unit Unit where
  unitName := .str ``opposite_tetrahedra_need_four "audit"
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
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.BinaryCochains.CrossPolytopePath
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "fn", "arg", "body", "body",
        "body", "body", "arg", "fn", "fn", "fn", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OppositeTetrahedraNeedFour

end

end Reg.D5.S3.Combinatorics.BinaryCochains.CrossPolytopePath
