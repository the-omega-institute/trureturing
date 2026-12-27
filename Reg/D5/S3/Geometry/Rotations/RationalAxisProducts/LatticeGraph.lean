import D5.S3.Geometry.Rotations.RationalAxisProducts.LatticeGraph
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registration for the distances between quaternion lattice classes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.LatticeGraph

open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.LatticeGraph
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Quaternion
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.LatticeVertices

namespace Distance

private abbrev sig : Signature :=
  signature ℕ (fun _ => ℍ[ℤ]) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ p q => padicValInt p (normSq q))
    (fun e => nomatch e)

/-- A distance that vanishes identically would fix every standard class. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    ∀ {p : ℕ} [Fact p.Prime],
      (latticeGraph p).Connected ∧ ∀ q : ℍ[ℤ], Primitive q →
        (latticeGraph p).dist (stdVertex p) (actV p (cls q) (stdVertex p)) = r.readout () p q

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hp : Primitive ⟨1, 1, 1, 0⟩ := by norm_num [Primitive]
  have h1 : (latticeGraph 3).dist (stdVertex 3) (actV 3 (cls ⟨1, 1, 1, 0⟩) (stdVertex 3)) = 0 :=
    (h (p := 3)).2 _ hp
  have h2 := ((connected_and_dist (p := 3)).1.dist_eq_zero_iff).mp h1
  refine (actV_cls_stdVertex_iff hp).mp h2.symm ?_
  rw [normSq_def']; norm_num

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine ⟨3, ⟨1, 0, 0, 0⟩, ⟨1, 1, 1, 0⟩, ?_⟩
  change padicValInt 3 (normSq (⟨1, 0, 0, 0⟩ : ℍ[ℤ])) ≠
    padicValInt 3 (normSq (⟨1, 1, 1, 0⟩ : ℍ[ℤ]))
  have e1 : normSq (⟨1, 0, 0, 0⟩ : ℍ[ℤ]) = 1 := by norm_num [normSq_def']
  have e2 : normSq (⟨1, 1, 1, 0⟩ : ℍ[ℤ]) = (3 : ℕ) := by norm_num [normSq_def']
  rw [e1, e2, padicValInt.one, padicValInt.self (by norm_num)]
  norm_num

def source : Registration arena (type_of% @connected_and_dist) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@connected_and_dist, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@connected_and_dist) (Realization sig) Unit Unit where
  unitName := .str ``connected_and_dist "__information_unit"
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
  readout := some (realize sig (fun _ p q => padicValInt p (normSq q))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.RationalAxisProducts.LatticeGraph
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Distance

end Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.LatticeGraph
