import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.Measures.AdjointCantorvalDistance
import D5.S3.Topology.Measures.AdjointCantorvalDistance.Classification
import D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection
import Mathlib.Tactic

/-! The observed family is the full center of distances indexed by the ratio. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace Reg.D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection

open _root_.D5.S3.Topology.Measures.AdjointCantorvalDistance _root_.D5.S3.Topology.Measures.AdjointCantorvalDistance.Classification
open _root_.D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection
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

private def observe (_ _ : Unit) (q : ℝ) : Set ℝ := distanceCenter (adjoint q)

private def actual := DependentFamily.realize signature observe (fun e => nomatch e)

private def erased :=
  DependentFamily.realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem observation_varies : observe () () (1 / 4) ≠ observe () () (1 / 5) := by
  intro h
  obtain ⟨K, _, _, _, _, _, _, _, _, hm⟩ :=
    upper_band_formula (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨L, _, _, _, _, _, _, _, _, hn⟩ :=
    upper_band_formula (1 / 5) (by norm_num) (by norm_num)
  change distanceCenter (adjoint (1 / 4)) = distanceCenter (adjoint (1 / 5)) at h
  rw [h] at hm
  have he := hm.unique hn
  norm_num at he

private abbrev allDistancesArena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ q : ℝ, 0 < q → q ≤ 1 / 3 →
    R.readout () () q =
      {0} ∪ ⋃ j : ℕ, (fun d => (q ^ 2) ^ j * d) ''
        (({q} ∪ (range fun n : ℕ => q - q ^ (n + 2)) ∪ Icc q ((1 - q) / 2)) ∩
          (Icc 0 (1 / 2 - q) ∪ (fun t => 1 / 2 - q + q / 2 * t) '' missingSums q))

private theorem erased_fails_all : ¬ allDistancesArena.Law erased := by
  intro h
  have he := h (1 / 4) (by norm_num) (by norm_num)
  have hzero : (0 : ℝ) ∈ erased.readout () () (1 / 4) := by
    rw [he]
    exact Or.inl rfl
  exact hzero

noncomputable def allDistancesFamily :
    DependentFamily.Registration allDistancesArena (type_of% (@intersection_formula)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨intersection_formula, erased, erased_fails_all⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails_all⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    rintro ⟨⟩
    exact ⟨(), 1 / 4, 1 / 5, observation_varies⟩

noncomputable def allDistancesRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@intersection_formula) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection.intersection_formula.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection.allDistancesFamily
  realizationSource := none
  generated := false
  arena := .source ⟨allDistancesArena⟩
  objectArena := .source ⟨allDistancesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source allDistancesArena ⟨allDistancesFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection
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


private def observeLiteral (_ _ : Unit) (q : ℝ) : Set ℝ := distanceCenter (literalAdjoint q)

private def actualLiteral := DependentFamily.realize signature observeLiteral (fun e => nomatch e)

private abbrev literalDistancesArena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ q : ℝ, 0 < q → q ≤ 1 / 3 →
    R.readout () () q =
      (fun d => (q / (1 - q)) * d) ''
        ({0} ∪ ⋃ j : ℕ, (fun d => (q ^ 2) ^ j * d) ''
          (({q} ∪ (range fun n : ℕ => q - q ^ (n + 2)) ∪ Icc q ((1 - q) / 2)) ∩
            (Icc 0 (1 / 2 - q) ∪ (fun t => 1 / 2 - q + q / 2 * t) '' missingSums q)))

private theorem erased_fails_literal : ¬ literalDistancesArena.Law erased := by
  intro h
  have he := h (1 / 4) (by norm_num) (by norm_num)
  have hzero : (0 : ℝ) ∈ erased.readout () () (1 / 4) := by
    rw [he]
    exact ⟨0, Or.inl rfl, mul_zero _⟩
  exact hzero

private theorem literal_observation_varies :
    observeLiteral () () (1 / 4) ≠ observeLiteral () () (1 / 5) := by
  have greatest (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1 / 4) :
      IsGreatest (observeLiteral () () q)
        ((q / (1 - q)) * (1 / 2 - q + q ^ 2 / (2 * (1 + q)))) := by
    obtain ⟨K, _, _, _, _, _, _, _, _, hm⟩ := upper_band_formula q hq hq'
    change IsGreatest (distanceCenter (literalAdjoint q)) _
    rw [literal_all_distance_formula q hq hq', ← all_distance_formula q hq hq']
    refine ⟨⟨_, hm.1, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact mul_le_mul_of_nonneg_left (hm.2 ht) (div_nonneg hq.le (by linarith))
  intro h
  have hm := greatest (1 / 4) (by norm_num) (by norm_num)
  rw [h] at hm
  have he := hm.unique (greatest (1 / 5) (by norm_num) (by norm_num))
  norm_num at he

noncomputable def literalDistancesFamily :
    DependentFamily.Registration literalDistancesArena (type_of% (@literal_intersection_formula)) where
  actual := actualLiteral
  bridge := Iff.rfl
  variation := ⟨literal_intersection_formula, erased, erased_fails_literal⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails_literal⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    rintro ⟨⟩
    exact ⟨(), 1 / 4, 1 / 5, literal_observation_varies⟩

noncomputable def literalDistancesRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@literal_intersection_formula) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection.literal_intersection_formula.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection.literalDistancesFamily
  realizationSource := none
  generated := false
  arena := .source ⟨literalDistancesArena⟩
  objectArena := .source ⟨literalDistancesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source literalDistancesArena ⟨literalDistancesFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature observeLiteral (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection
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

private def observeMissing (_ _ : Unit) (q : ℝ) : Set ℝ := missingSums q

private abbrev compactArena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ q : ℝ, 0 < q → q ≤ 1 / 3 →
    IsCompact (R.readout () () q) ∧ (R.readout () () q).Nonempty ∧
    R.readout () () q = compactStep q (R.readout () () q) ∧
    ∀ L : Set ℝ, L ⊆ Icc 0 1 → IsCompact L → L.Nonempty →
      L = compactStep q L → L = R.readout () () q

private theorem compactErasedFails : ¬ compactArena.Law erased := by
  intro h
  exact (h (1 / 4) (by norm_num) (by norm_num)).2.1.ne_empty rfl

private theorem missing_varies : observeMissing () () (1 / 4) ≠ observeMissing () () (1 / 5) := by
  obtain ⟨K, _, _, _, _, _, rfl, hm, _, _⟩ :=
    upper_band_formula (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨L, _, _, _, _, _, rfl, hn, _, _⟩ :=
    upper_band_formula (1 / 5) (by norm_num) (by norm_num)
  intro h
  change missingSums (1 / 4) = missingSums (1 / 5) at h
  rw [h] at hm
  have he := hm.unique hn
  norm_num at he

noncomputable def compactFamily :
    DependentFamily.Registration compactArena (type_of% (@compact_missing_sums)) where
  actual := DependentFamily.realize signature observeMissing (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨compact_missing_sums, erased, compactErasedFails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, compactErasedFails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    rintro ⟨⟩
    exact ⟨(), 1 / 4, 1 / 5, missing_varies⟩

noncomputable def compactRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@compact_missing_sums) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection.compact_missing_sums.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection.compactFamily
  realizationSource := none
  generated := false
  arena := .source ⟨compactArena⟩
  objectArena := .source ⟨compactArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source compactArena ⟨compactFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature observeMissing (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {

      path := #["body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {

      path := #["body", "body", "body", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {

      path := #["body", "body", "body", "arg", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {

      path := #["body", "body", "body", "arg", "arg", "arg", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Reg.D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection
