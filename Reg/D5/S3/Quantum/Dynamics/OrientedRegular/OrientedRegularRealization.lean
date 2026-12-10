import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization
import Reg.Support.DependentFamily

/-! Source-bound observations of signed entries and support degrees. -/

namespace Reg.D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization

open _root_.D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Matrix
attribute [local instance 5] Classical.propDecidable

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u

private abbrev Edge := ULift.{u} (Fin 2)

private def edge : Matrix Edge.{u} Edge.{u} ℂ :=
  fun v w => if v.down = w.down then 0 else if v.down = 0 then 1 else -1

namespace Diagonal

private abbrev signature : Signature where
  Params := Σ V : Type u, Σ _ : Matrix V V ℂ, V
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p w => p.2.1 p.2.2 w) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} {A : Matrix V V ℂ} (_h : IsSigned A) (v : V),
    R.readout () ⟨V, A, v⟩ v = 0

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have bad := h (V := Edge.{u}) (A := 0) ⟨by simp, by simp⟩ (ULift.up 0)
  exact one_ne_zero bad

def evidence : Registration arena.{u} (type_of% @IsSigned.diag.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@IsSigned.diag, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := by
    intro _
    refine ⟨⟨Edge.{u}, edge, ULift.up 0⟩, ULift.up 0, ULift.up 1, ?_⟩
    change edge.{u} (ULift.up 0) (ULift.up 0) ≠ edge.{u} (ULift.up 0) (ULift.up 1)
    norm_num [edge]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IsSigned.diag.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization.IsSigned.diag.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization.Diagonal.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p w => p.2.1 p.2.2 w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Diagonal

private abbrev DegreeParams := Σ V : Type u, Σ _ : Fintype V, Matrix V V ℂ

private abbrev degreeSignature : Signature where
  Params := DegreeParams.{u}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def degreeReadout (p : DegreeParams.{u}) (v : p.1) : ℕ :=
  @degree p.1 p.2.1 p.2.2 v

private def degreeActual : Realization degreeSignature.{u} :=
  realize degreeSignature (fun _ p v => degreeReadout p v) (fun e => nomatch e)

private def degreeRejected : Realization degreeSignature.{u} :=
  realize degreeSignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev Isolate := ULift.{u} Unit

private theorem isolatedSigned : IsSigned (0 : Matrix Isolate.{u} Isolate.{u} ℂ) :=
  ⟨by simp, by simp⟩

private theorem isolatedConnected : (support 0 isolatedSigned.{u}).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨ULift.up (), fun b => ?_⟩
  rw [Subsingleton.elim b (ULift.up ())]

private abbrev DegreeSample := ULift.{u} (Fin 3)

private def edgeAndIsolate : Matrix DegreeSample.{u} DegreeSample.{u} ℂ :=
  fun v w => if v.down = 0 ∧ w.down = 1 then 1
    else if v.down = 1 ∧ w.down = 0 then -1 else 0

private theorem degree_dependence : ObservationalDependence degreeSignature.{u} degreeActual := by
  intro _
  refine ⟨⟨DegreeSample.{u}, inferInstance, edgeAndIsolate⟩, ULift.up 0, ULift.up 2, ?_⟩
  change degree edgeAndIsolate (ULift.up 0) ≠ degree edgeAndIsolate (ULift.up 2)
  have isolated : degree edgeAndIsolate (ULift.up 2 : DegreeSample.{u}) = 0 := by
    simp [degree, edgeAndIsolate]
  rw [isolated]
  apply Nat.ne_of_gt
  unfold degree
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨ULift.up 1, Finset.mem_univ _, by simp [edgeAndIsolate]⟩

namespace GraphDegree

private abbrev arena : Arena where
  signature := degreeSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] (A : Matrix V V ℂ)
    (h : IsSigned A) (v : V),
    R.readout () ⟨V, inferInstance, A⟩ v = (support A h).degree v

private theorem rejected_law : ¬ arena.{u}.Law degreeRejected := by
  intro h
  have bad := h 0 isolatedSigned.{u} (ULift.up ())
  change 1 = _ at bad
  rw [← degree_eq_graph_degree] at bad
  simp [degree] at bad

def evidence : Registration arena.{u} (type_of% @degree_eq_graph_degree.{u}) where
  actual := degreeActual
  bridge := Iff.rfl
  variation := ⟨@degree_eq_graph_degree, degreeRejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨degreeRejected, fun j hj => (hj (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := degree_dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@degree_eq_graph_degree.{u}) (Realization degreeSignature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization.degree_eq_graph_degree.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization.GraphDegree.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize degreeSignature (fun _ p v => degreeReadout p v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GraphDegree

namespace Lift

private abbrev arena : Arena where
  signature := degreeSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V]
    {M : Set V} {δ r : ℕ} {A : Matrix V V ℂ}
    (hA : IsSigned A) (_hc : (support A hA).Connected) (_hM : M.Nonempty)
    (_indep : ∀ v ∈ M, ∀ w ∈ M, A v w = 0)
    (_positive : 0 < δ) (_uniform : ∀ v ∈ M, R.readout () ⟨V, inferInstance, A⟩ v = δ)
    (_even : Even r) (_hr : 2 ≤ r) (_bound : ∀ v, degree A v ≤ δ * r),
    Nonempty (RegularLift M δ r A)

private theorem rejected_law : ¬ arena.{u}.Law degreeRejected := by
  intro h
  let v : Isolate.{u} := ULift.up ()
  let m : (Set.univ : Set Isolate.{u}) := ⟨v, Set.mem_univ _⟩
  obtain ⟨L⟩ := h (M := Set.univ) (δ := 1) (r := 2) isolatedSigned.{u} isolatedConnected
    ⟨v, m.property⟩ (by simp) (by decide) (by intros; rfl) (by decide) (by decide)
    (by simp [degree])
  letI := L.finiteVertex
  letI := L.decidableVertex
  have columnZero (x : L.vertex) : L.adjacency x (L.marked m) = 0 := by
    have entry := congrFun (congrFun L.intertwines x) v
    have scaled : (2 : ℂ) • (0 : Matrix Isolate.{u} Isolate.{u} ℂ) = 0 := smul_zero _
    change (L.adjacency * L.Q) x v = (L.Q * ((2 : ℂ) • (0 : Matrix Isolate.{u} Isolate.{u} ℂ))) x v at entry
    rw [scaled, Matrix.mul_zero, Matrix.zero_apply, Matrix.mul_apply] at entry
    simp_rw [show ∀ y, L.Q y v = if y = L.marked m then 1 else 0 from L.markedColumn m,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at entry
    exact entry
  have rowZero (x : L.vertex) : L.adjacency (L.marked m) x = 0 := by
    rw [L.signed.skew x (L.marked m), columnZero, neg_zero]
  have regular := L.regular (L.marked m)
  rw [← degree_eq_graph_degree] at regular
  norm_num [degree, rowZero] at regular

def evidence : Registration arena.{u} (type_of% @regularLift.{u}) where
  actual := degreeActual
  bridge := Iff.rfl
  variation := ⟨@regularLift, degreeRejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨degreeRejected, fun j hj => (hj (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := degree_dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@regularLift.{u}) (Realization degreeSignature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization.regularLift.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization.Lift.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize degreeSignature (fun _ p v => degreeReadout p v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization
    definition := none
    coordinates := #[0, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "domain", "body", "body", "fn", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Lift

end
end Reg.D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization
