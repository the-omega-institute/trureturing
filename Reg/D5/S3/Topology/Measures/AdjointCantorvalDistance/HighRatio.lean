import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.Measures.AdjointCantorvalDistance.HighRatio
import Mathlib.Tactic

/-! The theorem laws restrict the ratio, and the readouts are centers for all real ratios. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace Reg.D5.S3.Topology.Measures.AdjointCantorvalDistance.HighRatio

open _root_.D5.S3.Topology.Measures.AdjointCantorvalDistance
open _root_.D5.S3.Topology.Measures.AdjointCantorvalDistance.Classification
open _root_.D5.S3.Topology.Measures.AdjointCantorvalDistance.HighRatio
open _root_.D5.S3.ConceptDynamics.InformationEscape

private abbrev signature : DependentFamily.Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Set ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ q : ℝ, 47 / 100 ≤ q → q < 1 / 2 → R.readout () () q = {0}

private def observeNormalized (_ _ : Unit) (q : ℝ) : Set ℝ :=
  distanceCenter (adjoint q)

private def observeLiteral (_ _ : Unit) (q : ℝ) : Set ℝ :=
  distanceCenter (literalAdjoint q)

private def actualNormalized :=
  DependentFamily.realize signature observeNormalized (fun e => nomatch e)

private def actualLiteral :=
  DependentFamily.realize signature observeLiteral (fun e => nomatch e)

private def erased := DependentFamily.realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hzero : (0 : ℝ) ∈ erased.readout () () (47 / 100) := by
    rw [h (47 / 100) (by norm_num) (by norm_num)]
    simp
  exact hzero

private theorem quarter_normalized :
    (1 / 4 : ℝ) ∈ distanceCenter (adjoint (1 / 4)) := by
  rw [all_distance_formula _ (by norm_num) (by norm_num)]
  apply Or.inr
  apply mem_iUnion.mpr
  refine ⟨0, 1 / 4, ?_, by simp⟩
  simp

private theorem quarter_literal :
    (1 / 12 : ℝ) ∈ distanceCenter (literalAdjoint (1 / 4)) := by
  rw [literal_all_distance_formula _ (by norm_num) (by norm_num),
    ← all_distance_formula _ (by norm_num) (by norm_num)]
  exact ⟨1 / 4, quarter_normalized, by norm_num⟩

noncomputable def normalizedFamily :
    DependentFamily.Registration arena (type_of% (@normalized_center_eq_singleton)) where
  actual := actualNormalized
  bridge := Iff.rfl
  variation := ⟨normalized_center_eq_singleton, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 1 / 4, 47 / 100, ?_⟩
    change distanceCenter (adjoint (1 / 4)) ≠ distanceCenter (adjoint (47 / 100))
    intro he
    have hw := quarter_normalized
    rw [he, normalized_center_eq_singleton (47 / 100) (by norm_num) (by norm_num)] at hw
    norm_num at hw

noncomputable def literalFamily :
    DependentFamily.Registration arena (type_of% (@literal_center_eq_singleton)) where
  actual := actualLiteral
  bridge := Iff.rfl
  variation := ⟨literal_center_eq_singleton, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 1 / 4, 47 / 100, ?_⟩
    change distanceCenter (literalAdjoint (1 / 4)) ≠ distanceCenter (literalAdjoint (47 / 100))
    intro he
    have hw := quarter_literal
    rw [he, literal_center_eq_singleton (47 / 100) (by norm_num) (by norm_num)] at hw
    norm_num at hw

noncomputable def normalizedRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@normalized_center_eq_singleton) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.AdjointCantorvalDistance.HighRatio.normalized_center_eq_singleton.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.AdjointCantorvalDistance.HighRatio.normalizedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨normalizedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature observeNormalized (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.AdjointCantorvalDistance.HighRatio
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

noncomputable def literalRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@literal_center_eq_singleton) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.AdjointCantorvalDistance.HighRatio.literal_center_eq_singleton.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.AdjointCantorvalDistance.HighRatio.literalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨literalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature observeLiteral (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.AdjointCantorvalDistance.HighRatio
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Topology.Measures.AdjointCantorvalDistance.HighRatio
