module

public import D5.S3.Combinatorics.SetFamily.SequentialRestriction
public import LeanInformationAuditInterface.Contract.Registration
public import Reg.Support.DependentFamily

import all D5.S3.Combinatorics.SetFamily.WeakGammaCycleCover

/-! Typed whole-family audits for preservation and its consumed inclusion helper. -/

public section

open Set LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Combinatorics.SetFamily.SequentialRestriction
open _root_.D5.S3.Combinatorics.SetFamily.WeakGammaCycleCover

universe u v

namespace Reg.D5.S3.Combinatorics.SetFamily.SequentialRestriction

namespace Preservation

abbrev sourceScope := type_of% (@sequential_preservation.{u, v})

structure SourceParams where
  ground : Type u
  system : RestrictionSystem.{u, v} ground
  family : Set (Set ground)
  length : ℕ
  scopes : ℕ → Set ground

abbrev signature : DependentFamily.Signature where
  Params := SourceParams.{u, v}
  State p := ∀ i, i < p.length → p.system.Data (p.scopes i)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def result (p : SourceParams.{u, v}) (r : signature.State p) : Prop :=
  (∀ (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ p.length) (i : ℕ) (hij : i < j),
    p.system.restrict (scope_in_prefix p.scopes hij)
      (evaluate p.system p.scopes r j hj hjn) = r i (lt_of_lt_of_le hij hjn)) ∧
  (∀ (j : ℕ) (hj : 1 ≤ j) (hjn : j < p.length),
    p.system.restrict inter_subset_left (evaluate p.system p.scopes r j hj hjn.le) =
      p.system.restrict inter_subset_right (r j hjn))

def actual : DependentFamily.Realization signature.{u, v} :=
  DependentFamily.realize signature (fun _ p r => result p r) (fun e => nomatch e)

def rejected : DependentFamily.Realization signature.{u, v} :=
  DependentFamily.realize signature (fun _ _ _ => False) (fun e => nomatch e)

def arena : DependentFamily.Arena where
  signature := signature.{u, v}
  Law Q := ∀ (p : SourceParams.{u, v}) (r : signature.State p),
    (¬ WeakGammaCycle p.family) →
    (∀ i < p.length, p.scopes i ∈ p.family) →
    (∀ (i : ℕ) (hi : i < p.length) (k : ℕ) (hk : k < p.length), i < k →
      p.system.restrict inter_subset_left (r i hi) =
        p.system.restrict inter_subset_right (r k hk)) →
    (∀ t, 1 ≤ t → t + 1 < p.length →
      (p.scopes t ∩ prefixUnion p.scopes t).Nonempty) → Q.readout () p r

theorem source_bridge : sourceScope.{u, v} ↔ arena.{u, v}.Law actual.{u, v} := by
  constructor
  · intro h p r hg hx hp ha
    exact h p.system p.family hg p.length p.scopes r hx hp ha
  · intro h V R H hg n X r hx hp ha
    exact h ⟨V, R, H, n, X⟩ r hg hx hp ha

private def constantSystem : RestrictionSystem.{u, v} (ULift.{u} Empty) where
  Data _ := ULift.{v} Bool
  restrict _ x := x
  restrict_id _ _ := rfl
  restrict_comp _ _ _ := rfl
  merge _ _ x _ := x
  merge_law _ _ _ _ h := ⟨rfl, h⟩

private def exampleParams : SourceParams.{u, v} :=
  ⟨ULift.{u} Empty, constantSystem, {∅}, 2, fun _ => ∅⟩

private def good : signature.State exampleParams.{u, v} := fun _ _ => ⟨true⟩
private def bad : signature.State exampleParams.{u, v} :=
  fun i _ => ⟨if i = 0 then true else false⟩

private theorem no_cycle : ¬ WeakGammaCycle exampleParams.{u, v}.family := by
  rintro ⟨k, hk, Y, a, _⟩
  exact (a 0).down.elim

private theorem positive_readout : actual.{u, v}.readout () exampleParams good := by
  exact sequential_preservation constantSystem {∅} no_cycle 2 (fun _ => ∅) good
    (fun _ _ => by simp) (fun _ _ _ _ _ => rfl) (fun t ht htn => by omega)

private theorem negative_readout : ¬ actual.{u, v}.readout () exampleParams bad := by
  intro h
  have heq := h.1 2 (by omega) (by omega) 1 (by omega)
  have hfalse : (true : Bool) = false := congrArg ULift.down heq
  cases hfalse

private theorem rejected_law : ¬ arena.{u, v}.Law rejected.{u, v} := by
  intro h
  exact h exampleParams good no_cycle (fun _ _ => by simp [exampleParams])
    (fun _ _ _ _ _ => rfl) (fun t ht htn => by change t + 1 < 2 at htn; omega)

def familyEvidence : DependentFamily.Registration arena.{u, v} sourceScope.{u, v} where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@sequential_preservation.{u, v}), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, (by
    intro j hne
    exact (hne (Subsingleton.elim _ _)).elim), rfl, rejected_law⟩,
    fun i => nomatch i⟩
  dependence := by
    intro i
    refine ⟨exampleParams, good, bad, ?_⟩
    intro h
    exact negative_readout (Eq.mp h positive_readout)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@sequential_preservation.{u, v})
    (DependentFamily.Realization signature.{u, v}) Type Unit where
  unitName := `D5.S3.Combinatorics.SetFamily.SequentialRestriction.sequential_preservation.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SetFamily.SequentialRestriction.Preservation.familyEvidence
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
    (fun _ p r => result p r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamily.SequentialRestriction
    definition := none
    coordinates := #[0, 1, 2, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Preservation

namespace Inclusion

abbrev sourceScope := type_of% (@scope_in_prefix.{u})

structure SourceParams where
  ground : Type u
  index : ℕ
  length : ℕ

abbrev signature : DependentFamily.Signature where
  Params := SourceParams.{u}
  State p := ℕ → Set p.ground
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature
    (fun _ p X => X p.index ⊆ prefixUnion X p.length) (fun e => nomatch e)

def rejected : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature (fun _ _ _ => False) (fun e => nomatch e)

def arena : DependentFamily.Arena where
  signature := signature.{u}
  Law Q := ∀ (p : SourceParams.{u}) (X : signature.State p),
    p.index < p.length → Q.readout () p X

theorem source_bridge : sourceScope.{u} ↔ arena.{u}.Law actual.{u} := by
  constructor
  · intro h p X hi
    exact h X hi
  · intro h V X i j hij
    exact h ⟨V, i, j⟩ X hij

private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  exact h ⟨ULift.{u} PUnit, 0, 1⟩ (fun _ => ∅) (by omega)

def familyEvidence : DependentFamily.Registration arena.{u} sourceScope.{u} where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@scope_in_prefix.{u}), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, (by
    intro j hne
    exact (hne (Subsingleton.elim _ _)).elim), rfl, rejected_law⟩,
    fun i => nomatch i⟩
  dependence := by
    intro i
    refine ⟨⟨ULift.{u} PUnit, 0, 0⟩, (fun _ => ∅), (fun _ => univ), ?_⟩
    intro heq
    have hempty : actual.readout i ⟨ULift.{u} PUnit, 0, 0⟩ (fun _ => ∅) := empty_subset _
    have hbad := Eq.mp heq hempty
    exact hbad (show (⟨PUnit.unit⟩ : ULift.{u} PUnit) ∈ (univ : Set _) from mem_univ _)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@scope_in_prefix.{u}) (DependentFamily.Realization signature.{u}) Type Unit where
  unitName := `D5.S3.Combinatorics.SetFamily.SequentialRestriction.scope_in_prefix.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SetFamily.SequentialRestriction.Inclusion.familyEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨familyEvidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature.{u}
    (fun _ p X => X p.index ⊆ prefixUnion X p.length) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamily.SequentialRestriction
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Inclusion

end Reg.D5.S3.Combinatorics.SetFamily.SequentialRestriction
