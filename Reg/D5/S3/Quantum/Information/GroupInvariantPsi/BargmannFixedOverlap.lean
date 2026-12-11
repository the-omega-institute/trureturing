import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Information.GroupInvariantPsi.BargmannFixedOverlap

noncomputable section

namespace Reg.D5.S3.Quantum.Information.GroupInvariantPsi.BargmannFixedOverlap

open _root_.D5.S3.Quantum.Information.GroupInvariantPsi.BargmannFixedOverlap
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix

abbrev signature : Signature where
  Params := Unit
  State _ := ℂ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ → ℝ → ℝ → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev actual : Realization signature :=
  realize signature (fun _ _ z => Realizes z) (fun e => nomatch e)

private def allEdges : Realization signature :=
  realize signature (fun _ _ _ _ _ _ => True) (fun e => nomatch e)

private theorem octant_edges (u v t : ℝ) :
    Realizes ((1 + Complex.I) / 4) u v t ↔ u = 1 / 2 ∧ v = 1 / 2 ∧ t = 1 / 2 := by
  have ho : Realizes ((1 + Complex.I) / 4) (1 / 2) (1 / 2) (1 / 2) := by
    refine ⟨![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ?_⟩
    norm_num [dotProduct, Fin.sum_univ_three, squaredOverlap,
      _root_.D5.S3.Quantum.Information.GroupInvariantPsi.C129QubitBargmann.explicit_qubit_orientation.1]
  have he := equal_edges_at_threshold ((1 + Complex.I) / 4) ⟨_, _, _, ho⟩
    (by norm_num : 27 * (((1 + Complex.I) / 4).re ^ 2 +
      ((1 + Complex.I) / 4).im ^ 2) = (1 + 2 * ((1 + Complex.I) / 4).re) ^ 3) u v t
  norm_num at he
  exact he

private def evidence (law : Realization signature → Prop) (statement : Prop)
    (bridge : statement ↔ law actual) (positive : statement)
    (negative : ¬ law allEdges) : Registration ⟨signature, law⟩ statement where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp positive, allEdges, negative⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨allEdges, fun other h => (h (Subsingleton.elim other role)).elim, rfl, negative⟩
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨(), (1 + Complex.I) / 4, 2, ?_⟩
    intro h
    have he := congrFun (congrFun (congrFun h (1 / 2)) (1 / 2)) (1 / 2)
    change Realizes ((1 + Complex.I) / 4) (1 / 2) (1 / 2) (1 / 2) =
      Realizes 2 (1 / 2) (1 / 2) (1 / 2) at he
    have hp := he.mp ((octant_edges _ _ _).mpr ⟨rfl, rfl, rfl⟩)
    have hs := ((labeled_edges_iff _ _ _ _).mp hp).2.2.2.1
    norm_num at hs

abbrev labeledArena : Arena where
  signature := signature
  Law R := ∀ z u v t,
    R.readout () () z u v t ↔
      u ∈ Set.Icc 0 1 ∧ v ∈ Set.Icc 0 1 ∧ t ∈ Set.Icc 0 1 ∧
      u + v + t = 1 + 2 * z.re ∧ u * v * t = z.re ^ 2 + z.im ^ 2

private theorem labeled_fails : ¬ labeledArena.Law allEdges := by
  intro h
  have he := ((h 0 0 0 0).mp trivial).2.2.2.1
  norm_num at he

def labeledEvidence : Registration labeledArena (type_of% (@labeled_edges_iff)) :=
  evidence labeledArena.Law _ Iff.rfl @labeled_edges_iff labeled_fails

def labeledRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
    (@labeled_edges_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GroupInvariantPsi.BargmannFixedOverlap.labeled_edges_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Information.GroupInvariantPsi.BargmannFixedOverlap.labeledEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨labeledArena⟩
  objectArena := .source ⟨labeledArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source labeledArena ⟨labeledEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => Realizes z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GroupInvariantPsi.BargmannFixedOverlap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev firstArena : Arena where
  signature := signature
  Law R := ∀ z u,
    (∃ v t, R.readout () () z u v t) ↔
      u ∈ Set.Icc 0 1 ∧ u ≤ 1 + 2 * z.re ∧ z.re ≤ 1 ∧
        4 * (z.re ^ 2 + z.im ^ 2) ≤ u * (1 + 2 * z.re - u) ^ 2

private theorem first_fails : ¬ firstArena.Law allEdges := by
  intro h
  have he := ((h 0 2).mp ⟨0, 0, trivial⟩).1.2
  norm_num at he

def firstEvidence : Registration firstArena (type_of% (@first_overlap_iff)) :=
  evidence firstArena.Law _ Iff.rfl @first_overlap_iff first_fails

def firstRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
    (@first_overlap_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GroupInvariantPsi.BargmannFixedOverlap.first_overlap_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Information.GroupInvariantPsi.BargmannFixedOverlap.firstEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨firstArena⟩
  objectArena := .source ⟨firstArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source firstArena ⟨firstEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => Realizes z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GroupInvariantPsi.BargmannFixedOverlap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "body", "fn",
        "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev intervalArena : Arena where
  signature := signature
  Law R := ∀ z, z ≠ 0 → (∃ u v t, R.readout () () z u v t) →
    let S := 1 + 2 * z.re
    let w := z.re ^ 2 + z.im ^ 2
    let g := fun u : ℝ => u * (S - u) ^ 2
    ∃ l h : ℝ,
      (∀ a, (a ∈ Set.Icc 0 (S / 3) ∧ g a = 4 * w) ↔ a = l) ∧
      (∀ a, (a ∈ Set.Icc (S / 3) (min 1 S) ∧ g a = 4 * w) ↔ a = h) ∧
      (∀ u, (∃ v t, R.readout () () z u v t) ↔ u ∈ Set.Icc l h)

private theorem interval_fails : ¬ intervalArena.Law allEdges := by
  intro h
  obtain ⟨l, r, _, _, hr⟩ := h 1 one_ne_zero ⟨1, 1, 1, trivial⟩
  have he := ((hr (r + 1)).mp ⟨0, 0, trivial⟩).2
  linarith

def intervalEvidence : Registration intervalArena (type_of% (@nonzero_overlap_interval)) :=
  evidence intervalArena.Law _ Iff.rfl @nonzero_overlap_interval interval_fails

def intervalRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
    (@nonzero_overlap_interval) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GroupInvariantPsi.BargmannFixedOverlap.nonzero_overlap_interval.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Information.GroupInvariantPsi.BargmannFixedOverlap.intervalEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨intervalArena⟩
  objectArena := .source ⟨intervalArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source intervalArena ⟨intervalEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => Realizes z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GroupInvariantPsi.BargmannFixedOverlap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "domain", "arg", "body", "arg", "body", "arg", "body",
        "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg",
        "body", "arg", "arg", "body", "fn", "arg", "arg", "body", "arg",
        "body", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev equalityArena : Arena where
  signature := signature
  Law R := ∀ z, (∃ u v t, R.readout () () z u v t) →
    27 * (z.re ^ 2 + z.im ^ 2) = (1 + 2 * z.re) ^ 3 → ∀ u v t,
    R.readout () () z u v t ↔
      u = (1 + 2 * z.re) / 3 ∧ v = (1 + 2 * z.re) / 3 ∧ t = (1 + 2 * z.re) / 3

private theorem equality_fails : ¬ equalityArena.Law allEdges := by
  intro h
  have he := (h 1 ⟨1, 1, 1, trivial⟩ (by norm_num) 0 0 0).mp trivial
  norm_num at he

def equalityEvidence : Registration equalityArena (type_of% (@equal_edges_at_threshold)) :=
  evidence equalityArena.Law _ Iff.rfl @equal_edges_at_threshold equality_fails

def equalityRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
    (@equal_edges_at_threshold) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GroupInvariantPsi.BargmannFixedOverlap.equal_edges_at_threshold.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Information.GroupInvariantPsi.BargmannFixedOverlap.equalityEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨equalityArena⟩
  objectArena := .source ⟨equalityArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source equalityArena ⟨equalityEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => Realizes z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GroupInvariantPsi.BargmannFixedOverlap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "domain", "arg", "body", "arg", "body", "arg", "body", "fn",
        "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn",
        "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Information.GroupInvariantPsi.BargmannFixedOverlap
