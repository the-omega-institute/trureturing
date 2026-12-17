import D5.S3.Geometry.PlanarTriangulation.Lawson
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Observe the size of the finite input point set. -/

namespace Reg.D5.S3.Geometry.PlanarTriangulation.Lawson

open Set LeanInformationAudit
open _root_.D5.S3.Geometry.PlanarTriangulation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev signature : Signature where
  Params := Unit
  State _ := Set Point
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ P => P.ncard) (fun e => nomatch e)

private def constantThree : Realization signature :=
  realize signature (fun _ _ _ => 3) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (P : Set Point), P.Finite → 3 ≤ R.readout () () P → GeneralPosition P →
    (∃ T, FullMesh P T) ∧
    ∀ T U, FullMesh P T → FullMesh P U →
      ∃ (m : ℕ) (F : ℕ → Set (Set Point)),
        F 0 = T ∧ F m = U ∧ (∀ i ≤ m, FullMesh P (F i)) ∧
        (∀ i < m, DiagonalFlip P (F i) (F (i + 1)) ∨ DiagonalFlip P (F (i + 1)) (F i))

private theorem constantThree_fails : ¬ arena.Law constantThree := by
  intro h
  let P : Set Point := {(0 : Point)}
  have hcard : P.ncard = 1 := by simp [P]
  have hP : P.Finite := Set.finite_singleton _
  have hgp : GeneralPosition P := by
    intro S hSP hS
    have hc := Set.ncard_le_ncard hSP hP
    omega
  obtain ⟨T, hT⟩ := (h P hP (show 3 ≤ 3 from le_rfl) hgp).1
  obtain ⟨S, hST, _⟩ := hT.2.1 (0 : Point) (by simp [P])
  obtain ⟨hSP, hS⟩ := hT.1 S hST
  have hc := Set.ncard_le_ncard hSP hP
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (∅ : Set Point), {(0 : Point)}, ?_⟩
  change (∅ : Set Point).ncard ≠ ({(0 : Point)} : Set Point).ncard
  simp

def realization : Registration arena (type_of% @exists_and_connected) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_and_connected, constantThree, constantThree_fails⟩
  sensitivity := ⟨fun i => ⟨constantThree,fun j h => (h (Subsingleton.elim j i)).elim,
    rfl,constantThree_fails⟩,fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exists_and_connected) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.PlanarTriangulation.exists_and_connected.__information_unit
  realizationName := `Reg.D5.S3.Geometry.PlanarTriangulation.Lawson.realization
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨realization⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ P => P.ncard) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PlanarTriangulation.Lawson
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end

end Reg.D5.S3.Geometry.PlanarTriangulation.Lawson
