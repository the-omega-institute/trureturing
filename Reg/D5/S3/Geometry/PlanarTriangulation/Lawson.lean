import D5.S3.Geometry.PlanarTriangulation.Lawson
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Observe whether the candidate family of triangles is a full mesh. -/

namespace Reg.D5.S3.Geometry.PlanarTriangulation.Lawson

open Set LeanInformationAudit
open _root_.D5.S3.Geometry.PlanarTriangulation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature where
  Params := Set Point
  State _ := Set (Set Point)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ => FullMesh) (fun e => nomatch e)

private def rejectAll : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (P : Set Point), P.Finite → 3 ≤ P.ncard → GeneralPosition P →
    (∃ T, R.readout () P T) ∧
    ∀ T U, FullMesh P T → FullMesh P U →
      ∃ (m : ℕ) (F : ℕ → Set (Set Point)),
        F 0 = T ∧ F m = U ∧ (∀ i ≤ m, FullMesh P (F i)) ∧
        (∀ i < m, DiagonalFlip P (F i) (F (i + 1)) ∨ DiagonalFlip P (F (i + 1)) (F i))

private theorem exists_triangle :
    ∃ P : Set Point, P.Finite ∧ P.ncard = 3 ∧ GeneralPosition P := by
  obtain ⟨b⟩ : Nonempty (AffineBasis (Fin 3) ℝ Point) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by
      simp [Module.finrank_fintype_fun_eq_card])
  let P := Set.range b
  have hP : P.Finite := Set.finite_range _
  have hc : P.ncard = 3 := by
    unfold P
    rw [← Set.image_univ, Set.ncard_image_of_injective _ b.ind.injective, Set.ncard_univ]
    simp
  refine ⟨P, hP, hc, fun S hSP hS => ?_⟩
  have e : S = P :=
    Set.eq_of_subset_of_ncard_le hSP (by rw [hc,hS]) hP
  subst S
  exact b.ind.range

private theorem rejectAll_fails : ¬ arena.Law rejectAll := by
  intro h
  obtain ⟨P,hP,hcard,hgp⟩ := exists_triangle
  obtain ⟨_, hFalse⟩ := (h P hP hcard.ge hgp).1
  exact hFalse

private theorem depends_on_triangles : ObservationalDependence signature actual := by
  intro i
  obtain ⟨P,hP,hcard,hgp⟩ := exists_triangle
  obtain ⟨T,hT⟩ := (exists_and_connected P hP hcard.ge hgp).1
  obtain ⟨x,hx⟩ := (Set.ncard_pos hP).mp (by omega : 0 < P.ncard)
  refine ⟨P,T,∅,fun he => ?_⟩
  change FullMesh P T = FullMesh P ∅ at he
  have hf : FullMesh P ∅ := Eq.mp he hT
  obtain ⟨A,hA,_⟩ := hf.2.1 x hx
  exact hA

def realization : Registration arena (type_of% @exists_and_connected) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_and_connected,rejectAll,rejectAll_fails⟩
  sensitivity := ⟨fun i => ⟨rejectAll,fun j h => (h (Subsingleton.elim j i)).elim,
    rfl,rejectAll_fails⟩,fun e => nomatch e⟩
  dependence := depends_on_triangles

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
  readout := some (realize signature (fun _ => FullMesh) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PlanarTriangulation.Lawson
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "body"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end Reg.D5.S3.Geometry.PlanarTriangulation.Lawson
