import D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The dimension-dependent observation is the least winning horizon. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ n => burningTime 2 n) (fun anchor => nomatch anchor)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun anchor => nomatch anchor)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ n : ℕ, 2 ≤ n → n ≤ 6 → r.readout () () n = n

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad : (0 : ℕ) = 2 := h 2 (by decide) (by decide)
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 2, 3, ?_⟩
  change burningTime 2 2 ≠ burningTime 2 3
  rw [burning_time_eq 2 (by decide) (by decide), burning_time_eq 3 (by decide) (by decide)]
  decide

noncomputable def evidence : Registration arena (type_of% burning_time_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨burning_time_eq, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro other h
      exact (h (Subsingleton.elim other role)).elim
    · intro anchor
      exact nomatch anchor
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    burning_time_eq (Realization signature) Unit Unit where
  unitName := .str ``burning_time_eq "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => burningTime 2 n) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning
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

open Finset

noncomputable section

namespace SpreadMembership

private abbrev signature : Signature where
  Params := ℕ
  State := fun n => Finset (Vertex n)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ n := Finset (Vertex n)
  Anchor := Empty
  finiteAnchor := inferInstance

/-- Observe the selected source operation over its full state family. -/
private def actual : Realization signature :=
  realize signature (fun _ _ => spread) (fun anchor => nomatch anchor)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun anchor => nomatch anchor)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ {n : ℕ} (s : Finset (Vertex n)) (b : Vertex n),
    b ∈ r.readout () n s ↔ b ∈ s ∨ ∃ a ∈ s, Adjacent a b

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  exact Finset.notMem_empty (∅ : Vertex 0)
    ((h {∅} ∅).mpr (Or.inl (Finset.mem_singleton_self _)))

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, ∅, {∅}, ?_⟩
  change spread (∅ : Finset (Vertex 0)) ≠ spread {∅}
  intro h
  have hm : (∅ : Vertex 0) ∈ spread {∅} :=
    (mem_spread _ _).mpr (Or.inl (Finset.mem_singleton_self _))
  rw [← h] at hm
  exact Finset.notMem_empty _ (by simpa only [spread, Finset.biUnion_empty, Finset.union_empty] using hm)

private theorem source_equivalence : (type_of% @mem_spread) ↔ arena.Law actual :=
  Iff.rfl

def evidence : Registration arena (type_of% @mem_spread) where
  actual := actual
  bridge := source_equivalence
  variation := ⟨source_equivalence.mp (by exact @mem_spread), rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro other h
      exact (h (Subsingleton.elim other role)).elim
    · intro anchor
      exact nomatch anchor
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_spread) (Realization signature) Unit Unit where
  unitName := .str ``mem_spread "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ => spread) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SpreadMembership

namespace DistanceStep

private abbrev signature : Signature where
  Params := Σ n : ℕ, Vertex n
  State := fun p => Vertex p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

/-- Observe the selected source operation over its full state family. -/
private def actual : Realization signature :=
  realize signature (fun _ p => distance p.2) (fun anchor => nomatch anchor)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun anchor => nomatch anchor)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ {n : ℕ} (a b : Vertex n) (radius : ℕ),
    r.readout () ⟨n, a⟩ b ≤ radius + 1 ↔
      distance a b ≤ radius ∨ ∃ c, distance a c ≤ radius ∧ Adjacent c b

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have rhs := (h (n := 2) ∅ Finset.univ 0).mp (by decide)
  exact (by decide : ¬ distance (∅ : Vertex 2) Finset.univ ≤ 0 + 1)
    ((distance_succ_iff _ _ _).mpr rhs)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, ∅⟩, ∅, Finset.univ, ?_⟩
  change distance (∅ : Vertex 1) ∅ ≠ distance ∅ Finset.univ
  decide

private theorem source_equivalence : (type_of% @distance_succ_iff) ↔ arena.Law actual :=
  Iff.rfl

def evidence : Registration arena (type_of% @distance_succ_iff) where
  actual := actual
  bridge := source_equivalence
  variation := ⟨source_equivalence.mp (by exact @distance_succ_iff), rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro other h
      exact (h (Subsingleton.elim other role)).elim
    · intro anchor
      exact nomatch anchor
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@distance_succ_iff) (Realization signature) Unit Unit where
  unitName := .str ``distance_succ_iff "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p => distance p.2) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DistanceStep

namespace Eligibility

private abbrev signature : Signature where
  Params := Σ n : ℕ, State n
  State := fun p => Finset (Vertex p.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset (Vertex p.1)
  Anchor := Empty
  finiteAnchor := inferInstance

/-- Observe the selected source operation over its full state family. -/
private def actual : Realization signature :=
  realize signature (fun _ p => eligible p.2) (fun anchor => nomatch anchor)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun anchor => nomatch anchor)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ {n k : ℕ} {s : State n} {menu : Finset (Vertex n)},
    0 < k → LegalMenu k s menu → spread s.burned ≠ Finset.univ →
    (r.readout () ⟨n, s⟩ menu).Nonempty

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have hm : LegalMenu 1 (initial 0) Finset.univ := by
    unfold LegalMenu
    decide
  have hs : spread (initial 0).burned ≠ Finset.univ := by decide
  exact Finset.not_nonempty_empty (h (by decide) hm hs)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨0, initial 0⟩, ∅, Finset.univ, ?_⟩
  change eligible (initial 0) ∅ ≠ eligible (initial 0) Finset.univ
  decide

private theorem source_equivalence : (type_of% @eligible_nonempty) ↔ arena.Law actual :=
  Iff.rfl

def evidence : Registration arena (type_of% @eligible_nonempty) where
  actual := actual
  bridge := source_equivalence
  variation := ⟨source_equivalence.mp (by exact @eligible_nonempty), rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro other h
      exact (h (Subsingleton.elim other role)).elim
    · intro anchor
      exact nomatch anchor
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eligible_nonempty) (Realization signature) Unit Unit where
  unitName := .str ``eligible_nonempty "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p => eligible p.2) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Eligibility

namespace DimensionHorizon

private abbrev signature : Signature where
  Params := Σ _ : ℕ, ℕ
  State := fun _ => ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := State p.2 → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

/-- Observe the selected source operation over its full state family. -/
private def actual : Realization signature :=
  realize signature (fun _ p => Wins (n := p.2) p.1) (fun anchor => nomatch anchor)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun anchor => nomatch anchor)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ {k n : ℕ}, 0 < k → 2 ≤ n → r.readout () ⟨k, n⟩ n (initial n)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  exact h (k := 1) (n := 2) (by decide) (by decide)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 2⟩, 0, 2, ?_⟩
  change Wins 1 0 ≠ Wins 1 2
  intro h
  have hwin := wins_dimension (k := 1) (n := 2) (by decide) (by decide)
  have hlose : ¬ Wins 1 0 (initial 2) := by
    change (∅ : Finset (Vertex 2)) ≠ Finset.univ
    exact fun h => Finset.notMem_empty (∅ : Vertex 2) (h.symm ▸ Finset.mem_univ _)
  exact hlose ((congrFun h (initial _)).symm ▸ hwin)

private theorem source_equivalence : (type_of% @wins_dimension) ↔ arena.Law actual :=
  Iff.rfl

def evidence : Registration arena (type_of% @wins_dimension) where
  actual := actual
  bridge := source_equivalence
  variation := ⟨source_equivalence.mp (by exact @wins_dimension), rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro other h
      exact (h (Subsingleton.elim other role)).elim
    · intro anchor
      exact nomatch anchor
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@wins_dimension) (Realization signature) Unit Unit where
  unitName := .str ``wins_dimension "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p => Wins (n := p.2) p.1) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DimensionHorizon

namespace TimeFromBounds

private abbrev signature : Signature where
  Params := ℕ
  State := fun _ => ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

/-- Observe the selected source operation over its full state family. -/
private def actual : Realization signature :=
  realize signature (fun _ k n => burningTime k n) (fun anchor => nomatch anchor)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun anchor => nomatch anchor)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ {k n t : ℕ}, Wins k (t + 1) (initial n) → ¬ Wins k t (initial n) →
    r.readout () k n = t + 1

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have hwin := wins_dimension (k := 2) (n := 2) (by decide) (by decide)
  have hlose : ¬ Wins 2 1 (initial 2) := by
    intro early
    have hle : burningTime 2 2 ≤ 1 := Nat.sInf_le early
    rw [burning_time_eq 2 (by decide) (by decide)] at hle
    omega
  exact (by decide : (0 : ℕ) ≠ 2) (h (k := 2) (n := 2) (t := 1) hwin hlose)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨2, 2, 3, ?_⟩
  change burningTime 2 2 ≠ burningTime 2 3
  rw [burning_time_eq 2 (by decide) (by decide), burning_time_eq 3 (by decide) (by decide)]
  decide

private theorem source_equivalence : (type_of% @burning_time_eq_of_bounds) ↔ arena.Law actual :=
  Iff.rfl

def evidence : Registration arena (type_of% @burning_time_eq_of_bounds) where
  actual := actual
  bridge := source_equivalence
  variation := ⟨source_equivalence.mp (by exact @burning_time_eq_of_bounds), rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro other h
      exact (h (Subsingleton.elim other role)).elim
    · intro anchor
      exact nomatch anchor
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@burning_time_eq_of_bounds) (Realization signature) Unit Unit where
  unitName := .str ``burning_time_eq_of_bounds "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ k n => burningTime k n) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TimeFromBounds

end

end Reg.D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning
