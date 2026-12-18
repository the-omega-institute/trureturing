import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.Measures.AdjointCantorvalDistance
import Mathlib.Tactic

/-! The observed family is the full center of distances indexed by the ratio. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace Reg.D5.S3.Topology.Measures.AdjointCantorvalDistance

open _root_.D5.S3.Topology.Measures.AdjointCantorvalDistance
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

private abbrev arena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ q : ℝ, 0 < q → q ≤ 1 / 4 →
    ∃ K : Set ℝ, K ⊆ Icc 0 1 ∧ IsCompact K ∧ K.Nonempty ∧
      K = compactStep q K ∧
      (∀ L : Set ℝ, L ⊆ Icc 0 1 → IsCompact L → L.Nonempty →
        L = compactStep q L → L = K) ∧
      K = missingSums q ∧
      IsGreatest K ((q - q ^ 2) / (1 - q ^ 2)) ∧
      R.readout () () q ∩ Icc (1 / 2 - q) ((1 - q) / 2) =
        (fun t => 1 / 2 - q + q / 2 * t) '' K ∧
      IsGreatest (R.readout () () q) (1 / 2 - q + q ^ 2 / (2 * (1 + q)))

private def erased :=
  DependentFamily.realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨K, _, _, _, _, _, _, _, _, hmax⟩ := h (1 / 4) (by norm_num) (by norm_num)
  exact hmax.1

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

noncomputable def family : DependentFamily.Registration arena (type_of% (@upper_band_formula)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨upper_band_formula, erased, erased_fails⟩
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
    exact ⟨(), 1 / 4, 1 / 5, observation_varies⟩

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@upper_band_formula) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.AdjointCantorvalDistance.upper_band_formula.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.AdjointCantorvalDistance.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.AdjointCantorvalDistance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg",
        "arg", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg",
        "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev allDistancesArena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ q : ℝ, 0 < q → q ≤ 1 / 4 →
    R.readout () () q =
      {0} ∪ ⋃ j : ℕ, (fun d => (q ^ 2) ^ j * d) ''
        ({q} ∪ (range fun n : ℕ => q - q ^ (n + 2)) ∪ Icc q (1 / 2 - q) ∪
          (fun t => 1 / 2 - q + q / 2 * t) '' missingSums q)

private theorem erased_fails_all : ¬ allDistancesArena.Law erased := by
  intro h
  have he := h (1 / 4) (by norm_num) (by norm_num)
  have hzero : (0 : ℝ) ∈ erased.readout () () (1 / 4) := by
    rw [he]
    exact Or.inl rfl
  exact hzero

noncomputable def allDistancesFamily :
    DependentFamily.Registration allDistancesArena (type_of% (@all_distance_formula)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨all_distance_formula, erased, erased_fails_all⟩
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
      (@all_distance_formula) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.AdjointCantorvalDistance.all_distance_formula.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.AdjointCantorvalDistance.allDistancesFamily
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
    owner := `D5.S3.Topology.Measures.AdjointCantorvalDistance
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
  Law R := ∀ q : ℝ, 0 < q → q ≤ 1 / 4 →
    R.readout () () q =
      (fun d => (q / (1 - q)) * d) ''
        ({0} ∪ ⋃ j : ℕ, (fun d => (q ^ 2) ^ j * d) ''
          ({q} ∪ (range fun n : ℕ => q - q ^ (n + 2)) ∪ Icc q (1 / 2 - q) ∪
            (fun t => 1 / 2 - q + q / 2 * t) '' missingSums q))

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
    DependentFamily.Registration literalDistancesArena (type_of% (@literal_all_distance_formula)) where
  actual := actualLiteral
  bridge := Iff.rfl
  variation := ⟨literal_all_distance_formula, erased, erased_fails_literal⟩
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
      (@literal_all_distance_formula) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.AdjointCantorvalDistance.literal_all_distance_formula.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.AdjointCantorvalDistance.literalDistancesFamily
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
    owner := `D5.S3.Topology.Measures.AdjointCantorvalDistance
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

end Reg.D5.S3.Topology.Measures.AdjointCantorvalDistance
