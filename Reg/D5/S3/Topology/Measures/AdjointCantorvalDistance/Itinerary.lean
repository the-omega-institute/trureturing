import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.Measures.AdjointCantorvalDistance
import D5.S3.Topology.Measures.AdjointCantorvalDistance.Classification
import D5.S3.Topology.Measures.AdjointCantorvalDistance.Itinerary
import Mathlib.Tactic

/-! The observed family is the full center of distances indexed by the ratio. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace Reg.D5.S3.Topology.Measures.AdjointCantorvalDistance.Itinerary

open _root_.D5.S3.Topology.Measures.AdjointCantorvalDistance _root_.D5.S3.Topology.Measures.AdjointCantorvalDistance.Classification
open _root_.D5.S3.Topology.Measures.AdjointCantorvalDistance.Itinerary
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

private def observeEven (_ _ : Unit) (q : ℝ) : Set ℝ := evenMissingSums q

private theorem step_at_two_fifths (q : ℝ) (hq : 1 / 5 ≤ q) (hq' : q ≤ 1 / 4) :
    itineraryStep q (2 / 5) = (if (2 / 5 : ℝ) ∈ Icc (2 * q) (1 - q) then 0 else
      if (2 / 5 : ℝ) ∈ Ico (2 * q - q ^ 2) (2 * q) then (2 * q - 2 / 5) / q ^ 2 else
        if (2 / 5 : ℝ) ∈ Ioc (1 - q) (1 - q + q ^ 2) then (2 / 5 - 1 + q) / q ^ 2
          else 2) := by
  classical
  have hq0 : 0 < q := by linarith
  have hr : q ^ 2 < 2 / 5 := by nlinarith [mul_nonneg hq0.le (show 0 ≤ 1 / 4 - q by linarith)]
  have h : ∃ j : ℕ, (q ^ 2) ^ (j + 1) < 2 / 5 ∧ 2 / 5 ≤ (q ^ 2) ^ j :=
    ⟨0, by simpa using hr, by norm_num⟩
  have hzero : Classical.choose h = 0 := by
    by_contra hn
    have hp := pow_le_pow_of_le_one (sq_nonneg q) (show q ^ 2 ≤ 1 by linarith)
      (show 1 ≤ Classical.choose h by omega)
    rw [pow_one] at hp
    linarith [(Classical.choose_spec h).2]
  rw [itineraryStep, ite_eq_right (by norm_num : (2 / 5 : ℝ) ≠ 0), dite_eq_left h, hzero]
  norm_num

private theorem even_varies : observeEven () () (1 / 4) ≠ observeEven () () (1 / 5) := by
  have stepA : itineraryStep (1 / 5) (2 / 5) = 0 := by
    rw [step_at_two_fifths (1 / 5) (by norm_num) (by norm_num)]
    norm_num [Set.mem_Icc]
  have stepR : itineraryStep (1 / 4) (2 / 5) = 2 := by
    rw [step_at_two_fifths (1 / 4) (by norm_num) (by norm_num)]
    norm_num [Set.mem_Icc, Set.mem_Ioc, Set.mem_Ico]
  have hzero : itineraryStep (1 / 5) 0 = 0 := by simp [itineraryStep]
  have ha : (2 / 5 : ℝ) ∈ evenMissingSums (1 / 5) := by
    apply (itinerary_iff _ _ (by norm_num) (by norm_num)).mpr
    intro k
    cases k with
    | zero => norm_num
    | succ k =>
      rw [Function.iterate_succ_apply, stepA]
      rw [Function.iterate_fixed hzero]
      norm_num
  intro h
  change evenMissingSums (1 / 4) = evenMissingSums (1 / 5) at h
  have hm := (itinerary_iff (1 / 4) (2 / 5) (by norm_num) (by norm_num)).mp (h.symm ▸ ha) 1
  change itineraryStep (1 / 4) (2 / 5) ∈ Icc 0 1 at hm
  rw [stepR] at hm
  norm_num at hm

private abbrev itineraryArena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ q m : ℝ, 0 < q → q ≤ 1 / 3 →
    (m ∈ R.readout () () q ↔ ∀ k : ℕ, (itineraryStep q)^[k] m ∈ Icc 0 1)

private theorem itineraryErasedFails : ¬ itineraryArena.Law erased := by
  intro h
  have hzero : itineraryStep (1 / 4) 0 = 0 := by simp [itineraryStep]
  exact (h (1 / 4) 0 (by norm_num) (by norm_num)).mpr (fun k => by
    rw [Function.iterate_fixed hzero]
    norm_num)

noncomputable def itineraryFamily :
    DependentFamily.Registration itineraryArena (type_of% (@itinerary_iff)) where
  actual := DependentFamily.realize signature observeEven (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨itinerary_iff, erased, itineraryErasedFails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, itineraryErasedFails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    rintro ⟨⟩
    exact ⟨(), 1 / 4, 1 / 5, even_varies⟩

noncomputable def itineraryRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@itinerary_iff) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.AdjointCantorvalDistance.Itinerary.itinerary_iff.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.AdjointCantorvalDistance.Itinerary.itineraryFamily
  realizationSource := none
  generated := false
  arena := .source ⟨itineraryArena⟩
  objectArena := .source ⟨itineraryArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source itineraryArena ⟨itineraryFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature observeEven (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.AdjointCantorvalDistance.Itinerary
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev candidateArena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ q : ℝ, 0 < q → q ≤ 1 / 3 → ∀ n : ℕ, 2 ≤ n →
    (q - q ^ n ∈ R.readout () () q ↔ (4 * q - 2 * q ^ n - 1) / q ^ 2 ≤ 0 ∨
      ∀ k : ℕ, (itineraryStep q)^[k] ((4 * q - 2 * q ^ n - 1) / q ^ 2) ∈ Icc 0 1)

private theorem candidateErasedFails : ¬ candidateArena.Law erased := by
  intro h
  exact (h (1 / 4) (by norm_num) (by norm_num) 3 (by norm_num)).mpr (Or.inl (by norm_num))

noncomputable def candidateFamily :
    DependentFamily.Registration candidateArena (type_of% (@candidate_itinerary_iff)) where
  actual := DependentFamily.realize signature observe (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨candidate_itinerary_iff, erased, candidateErasedFails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, candidateErasedFails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    rintro ⟨⟩
    exact ⟨(), 1 / 4, 1 / 5, observation_varies⟩

noncomputable def candidateRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@candidate_itinerary_iff) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.AdjointCantorvalDistance.Itinerary.candidate_itinerary_iff.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.AdjointCantorvalDistance.Itinerary.candidateFamily
  realizationSource := none
  generated := false
  arena := .source ⟨candidateArena⟩
  objectArena := .source ⟨candidateArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source candidateArena ⟨candidateFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.AdjointCantorvalDistance.Itinerary
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Reg.D5.S3.Topology.Measures.AdjointCantorvalDistance.Itinerary
