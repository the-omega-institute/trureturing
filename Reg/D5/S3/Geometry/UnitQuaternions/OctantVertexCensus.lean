import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.UnitQuaternions.OctantVertexCensus

/-! Source-bound audits for the ordered faces, vertex count, primitivity and ray rigidity. -/

namespace Reg.D5.S3.Geometry.UnitQuaternions.OctantVertexCensus

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame (Triangle Vertex root centralChild)
open _root_.D5.S3.Geometry.UnitQuaternions.OctantVertexCensus
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

namespace Faces

abbrev signature := SingleDependentReadout.signature ℕ (fun _ => Triangle)
  (fun _ => List Triangle)

def actual : Realization signature :=
  realize signature (fun _ n t => faces n t) (fun e => nomatch e)

private def emptyFaces : Realization signature :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (n : ℕ) (t : Triangle), (r.readout () n t).length = 4 ^ n

private theorem empty_faces_fails : ¬ arena.Law emptyFaces := by
  intro law
  exact (by decide : (0 : ℕ) ≠ 4 ^ 0) (law 0 root)

def evidence : Registration arena (type_of% (@faces_length)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨faces_length, emptyFaces, empty_faces_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual emptyFaces empty_faces_fails
  dependence := by
    intro _
    exact ⟨0, root, centralChild root,
      (by decide +kernel : faces 0 root ≠ faces 0 (centralChild root))⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@faces_length) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OctantVertexCensus.faces_length.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OctantVertexCensus.Faces.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n t => faces n t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OctantVertexCensus
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Faces

private theorem vertices_change : verticesAtDepth 0 ≠ verticesAtDepth 1 := by
  intro same
  have count := congrArg Finset.card same
  rw [verticesAtDepth_card, verticesAtDepth_card] at count
  exact (by decide : (2 ^ 0 + 1) * (2 ^ 0 + 2) / 2 ≠
    (2 ^ 1 + 1) * (2 ^ 1 + 2) / 2) count

namespace Count

abbrev signature := SingleDependentReadout.signature Unit (fun _ => ℕ)
  (fun _ => Finset Vertex)

def actual : Realization signature :=
  realize signature (fun _ _ n => verticesAtDepth n) (fun e => nomatch e)

private def emptyVertices : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ n : ℕ, (r.readout () () n).card = (2 ^ n + 1) * (2 ^ n + 2) / 2

private theorem empty_vertices_fails : ¬ arena.Law emptyVertices := by
  intro law
  exact (by decide : (0 : ℕ) ≠ (2 ^ 0 + 1) * (2 ^ 0 + 2) / 2) (law 0)

def evidence : Registration arena (type_of% (@verticesAtDepth_card)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨verticesAtDepth_card, emptyVertices, empty_vertices_fails⟩
  sensitivity :=
    SingleDependentReadout.sensitivity arena.Law actual emptyVertices empty_vertices_fails
  dependence := by
    intro _
    exact ⟨(), 0, 1, vertices_change⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@verticesAtDepth_card) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OctantVertexCensus.verticesAtDepth_card.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OctantVertexCensus.Count.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => verticesAtDepth n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OctantVertexCensus
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Count

namespace Rigidity

/-- The two membership operands of the cross-depth comparison are two roles
of the same actual family, with independent interventions. -/
abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Finset Vertex
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ n => verticesAtDepth n) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {m n : ℕ} {u v : Vertex}, u ∈ r.readout false () m →
    v ∈ r.readout true () n → SamePositiveRay u v → u = v

private def twiceRoot : Vertex := root.a.add root.a

private def replaceRole (i : Bool) : Realization signature :=
  realize signature (fun j _ n => if j = i then {twiceRoot} else verticesAtDepth n)
    (fun e => nomatch e)

private theorem root_mem_zero : root.a ∈ verticesAtDepth 0 := by decide +kernel

private theorem twice_same_ray : SamePositiveRay root.a twiceRoot :=
  ⟨2, 1, by decide, by decide, rfl⟩

private theorem replace_role_fails (i : Bool) : ¬ arena.Law (replaceRole i) := by
  intro law
  cases i
  · have h : twiceRoot = root.a := law (m := 0) (n := 0)
      (by change twiceRoot ∈ ({twiceRoot} : Finset Vertex); simp)
      root_mem_zero ⟨1, 2, by decide, by decide, rfl⟩
    exact (by decide : twiceRoot ≠ root.a) h
  · have h : root.a = twiceRoot := law (m := 0) (n := 0)
      root_mem_zero (by change twiceRoot ∈ ({twiceRoot} : Finset Vertex); simp) twice_same_ray
    exact (by decide : root.a ≠ twiceRoot) h

def evidence : Registration arena (type_of% (@positive_ray_representative_unique)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@positive_ray_representative_unique, replaceRole false, replace_role_fails false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨replaceRole i, ?_, ?_, replace_role_fails i⟩
      · intro j different
        funext p n
        change verticesAtDepth n = if j = i then {twiceRoot} else verticesAtDepth n
        rw [ite_eq_right different]
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := by
    intro _
    exact ⟨(), 0, 1, vertices_change⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@positive_ray_representative_unique) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OctantVertexCensus.positive_ray_representative_unique.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OctantVertexCensus.Rigidity.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => verticesAtDepth n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OctantVertexCensus
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rigidity

namespace Primitive

abbrev signature := SingleDependentReadout.signature Unit (fun _ => ℕ)
  (fun _ => Finset Vertex)

def actual : Realization signature :=
  realize signature (fun _ _ n => verticesAtDepth n) (fun e => nomatch e)

private def twiceRoot : Vertex := root.a.add root.a

private def nonprimitiveVertices : Realization signature :=
  realize signature (fun _ _ _ => {twiceRoot}) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (n : ℕ) (v : Vertex), v ∈ r.readout () () n →
    ∀ d : ℕ, d ∣ v.x → d ∣ v.y → d ∣ v.z → d = 1

private theorem nonprimitive_vertices_fail : ¬ arena.Law nonprimitiveVertices := by
  intro law
  have hmem : twiceRoot ∈ nonprimitiveVertices.readout () () 0 := by
    change twiceRoot ∈ ({twiceRoot} : Finset Vertex)
    exact Finset.mem_singleton_self _
  have hx : 2 ∣ twiceRoot.x := ⟨1, rfl⟩
  have hy : 2 ∣ twiceRoot.y := ⟨0, rfl⟩
  have hz : 2 ∣ twiceRoot.z := ⟨0, rfl⟩
  exact (by decide : (2 : ℕ) ≠ 1) (law 0 twiceRoot hmem 2 hx hy hz)

def evidence : Registration arena (type_of% (@verticesAtDepth_primitive)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨verticesAtDepth_primitive, nonprimitiveVertices, nonprimitive_vertices_fail⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual
    nonprimitiveVertices nonprimitive_vertices_fail
  dependence := by
    intro _
    exact ⟨(), 0, 1, vertices_change⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@verticesAtDepth_primitive) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OctantVertexCensus.verticesAtDepth_primitive.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OctantVertexCensus.Primitive.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => verticesAtDepth n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OctantVertexCensus
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Primitive

end
end Reg.D5.S3.Geometry.UnitQuaternions.OctantVertexCensus
