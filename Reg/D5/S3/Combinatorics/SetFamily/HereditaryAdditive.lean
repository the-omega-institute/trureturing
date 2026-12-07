import D5.S3.Combinatorics.SetFamily.HereditaryAdditive
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SetFamily.HereditaryAdditive

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Combinatorics.SetFamily.HereditaryAdditive
open scoped BigOperators

universe u v

abbrev sourceScope := type_of% (@uniformPartition_of_sum.{u, v})

structure SourceParams where
  ground : Type u
  index : Type v
  groundFinite : Fintype ground
  indexFinite : Fintype index
  counts : index → ℕ
  weights : index → ℕ
  target : ℕ

abbrev signature : DependentFamily.Signature where
  Params := SourceParams.{u, v}
  State p := Set (Set p.ground)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature.{u, v} :=
  DependentFamily.realize signature
    (fun _ p H => @UniformPartition p.ground p.groundFinite H p.target)
    (fun e => nomatch e)

def rejected : DependentFamily.Realization signature.{u, v} :=
  DependentFamily.realize signature (fun _ _ _ => False) (fun e => nomatch e)

def arena : DependentFamily.Arena where
  signature := signature.{u, v}
  Law R := ∀ (p : SourceParams.{u, v}) (H : Set (Set p.ground)),
    letI := p.groundFinite
    letI := p.indexFinite
    0 < Fintype.card p.ground →
    (∀ ⦃A B : Set p.ground⦄, A ⊆ B → B ∈ H → A ∈ H) →
    (∀ i, UniformPartition H (p.counts i)) →
    p.target ∣ Fintype.card p.ground →
    (∑ i, p.weights i * p.counts i) = p.target →
    R.readout () p H

theorem source_bridge : sourceScope.{u, v} ↔ arena.{u, v}.Law actual.{u, v} := by
  constructor
  · intro h p H hX hH ha hk hsum
    exact @h p.ground p.index p.groundFinite p.indexFinite hX H hH p.counts
      p.weights ha p.target hk hsum
  · intro h X ι instX instι hX H hH a w ha k hk hsum
    exact h ⟨X, ι, instX, instι, a, w, k⟩ H hX hH ha hk hsum

private def exampleParams : SourceParams.{u, v} :=
  ⟨ULift.{u} (Fin 1), ULift.{v} (Fin 1), inferInstance, inferInstance, fun _ => 1, fun _ => 1, 1⟩

private theorem example_card :
    @Fintype.card exampleParams.{u, v}.ground exampleParams.{u, v}.groundFinite = 1 := by
  change Fintype.card (ULift.{u} (Fin 1)) = 1
  simp

private theorem positive_readout :
    @UniformPartition exampleParams.ground exampleParams.groundFinite Set.univ 1 := by
  let e : exampleParams.ground ≃ Fin 1 := Equiv.ulift
  have dim : 1 = @Fintype.card exampleParams.ground exampleParams.groundFinite / 1 := by
    rw [Nat.div_one, example_card]
  let rectangle := (Equiv.prodUnique (Fin 1) (Fin 1)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (finCongr dim))
  exact ⟨e.trans rectangle, fun _ => Set.mem_univ _⟩

private theorem rejected_law : ¬ arena.{u, v}.Law rejected.{u, v} := by
  intro h
  have hcard := example_card.{u, v}
  let _ := exampleParams.{u, v}.indexFinite
  have hindex : Fintype.card exampleParams.{u, v}.index = 1 := by
    change Fintype.card (ULift.{v} (Fin 1)) = 1
    simp
  have hsum : (∑ _ : exampleParams.{u, v}.index, (1 : ℕ)) = 1 := by
    simpa using hindex
  exact h exampleParams Set.univ (by rw [hcard]; decide) (fun _ _ _ _ => Set.mem_univ _)
    (fun _ => positive_readout) (one_dvd _) hsum

def familyEvidence : DependentFamily.Registration arena.{u, v} sourceScope.{u, v} where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@uniformPartition_of_sum.{u, v}), rejected, rejected_law⟩
  sensitivity := ⟨fun i =>
    ⟨rejected, (by
      intro j hne
      change (j : Unit) ≠ (i : Unit) at hne
      exact (hne (Subsingleton.elim (α := Unit) _ _)).elim), rfl, rejected_law⟩,
    fun i => nomatch i⟩
  dependence := by
    intro i
    refine ⟨exampleParams, Set.univ, (∅ : Set (Set exampleParams.{u, v}.ground)), ?_⟩
    intro h
    have htrue : actual.{u, v}.readout i exampleParams Set.univ := positive_readout
    obtain ⟨_, hempty⟩ : actual.{u, v}.readout i exampleParams (∅ : Set (Set exampleParams.{u, v}.ground)) := Eq.mp h htrue
    exact hempty (0 : Fin 1)

/-- Observe the family of admissible sets over the original parameter telescope. -/
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@uniformPartition_of_sum.{u, v})
      (DependentFamily.Realization signature.{u, v}) Type Unit where
  unitName := `D5.S3.Combinatorics.SetFamily.HereditaryAdditive.uniformPartition_of_sum.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SetFamily.HereditaryAdditive.familyEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨familyEvidence.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature.{u, v}
    (fun _ p H => @UniformPartition p.ground p.groundFinite H p.target)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamily.HereditaryAdditive
    definition := none
    coordinates := #[0, 1, 2, 3, 7, 8, 10]
    readouts := #[{
      path := #[ "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body" ]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.SetFamily.HereditaryAdditive
