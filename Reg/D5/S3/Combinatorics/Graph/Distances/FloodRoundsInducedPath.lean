import D5.S3.Combinatorics.Graph.Distances.FloodRoundsInducedPath
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Distances.FloodRoundsInducedPath

open _root_.D5.S3.Combinatorics.Graph.Distances.FloodRoundsInducedPath
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph

noncomputable section

universe u

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

/-- The observation is the round index that is compared with the number of rounds. -/
private abbrev distanceArena : Arena where
  signature := signature
  Law R := ∀ {V : Type u} (G : SimpleGraph V) (O S : Set V),
    (∀ t : ℕ, flood G O S (t + 1) ≠ flood G O S t ↔
      ((R.readout () () t : ℕ) : ℕ∞) < floodRounds G O S) ∧
    floodRounds G O S = (⨆ (v : O) (_ : seedDist G O S v ≠ ⊤), seedDist G O S v) ∧
    ((∃ v : O, seedDist G O S v ≠ ⊤ ∧ seedDist G O S v = floodRounds G O S) ↔
      (S ∩ O).Nonempty ∧ floodRounds G O S ≠ ⊤) ∧
    (O.Finite → floodRounds G O S ≠ ⊤)

/-- On one edge with one seeded end the first round changes the wave and the second does not,
so the round index cannot be read as zero. -/
private theorem distance_rejected : ¬ distanceArena.{u}.Law zero := by
  intro h
  let S : Set (ULift.{u} Bool) := {⟨false⟩}
  have hlaw : ∀ t : ℕ, flood ⊤ Set.univ S (t + 1) ≠ flood ⊤ Set.univ S t ↔
      ((0 : ℕ) : ℕ∞) < floodRounds ⊤ Set.univ S := (h ⊤ Set.univ S).1
  have h1 : flood ⊤ Set.univ S 1 = Set.univ := by
    refine Set.eq_univ_of_forall fun v => ⟨?_, trivial⟩
    by_cases hv : v = ⟨false⟩
    · exact Or.inl ⟨hv, trivial⟩
    · exact Or.inr ⟨⟨false⟩, ⟨rfl, trivial⟩, Ne.symm hv⟩
  have h2 : flood ⊤ Set.univ S 2 = Set.univ := by
    refine Set.eq_univ_of_forall fun v => ⟨Or.inl ?_, trivial⟩
    change v ∈ flood ⊤ Set.univ S 1
    rw [h1]
    trivial
  have h0 : flood ⊤ Set.univ S 1 ≠ flood ⊤ Set.univ S 0 := by
    intro e
    have : (⟨true⟩ : ULift.{u} Bool) ∈ flood ⊤ Set.univ S 0 := by
      rw [← e, h1]
      trivial
    exact absurd (congrArg ULift.down (show _ = _ from this.1)) (by decide)
  exact (hlaw 1).2 ((hlaw 0).1 h0) (h2.trans h1.symm)

def distanceFamily : Registration distanceArena.{u}
    (type_of% (@flood_rounds_eq_largest_distance.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@flood_rounds_eq_largest_distance.{u}, zero, distance_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ distance_rejected
  dependence := depends

def distanceRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@flood_rounds_eq_largest_distance.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Distances.FloodRoundsInducedPath.flood_rounds_eq_largest_distance.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Distances.FloodRoundsInducedPath.distanceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨distanceArena.{u}⟩
  objectArena := .source ⟨distanceArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source distanceArena.{u} ⟨distanceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.FloodRoundsInducedPath
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-- The observation is the number of rounds that is matched with the length of a path. -/
private abbrev pathArena : Arena where
  signature := signature
  Law R := ∀ {V : Type u} (G : SimpleGraph V),
    (∀ S : Set V, S.Nonempty → ∀ k : ℕ,
      (∃ O : Set V, floodRounds G O S = ((R.readout () () k : ℕ) : ℕ∞)) ↔
        ∃ f : pathGraph (k + 1) ↪g G, f 0 ∈ S ∧ ∀ i, i ≠ 0 → f i ∉ S) ∧
    (∀ S : Set V, S.Nonempty → ∀ m : ℕ,
      IsGreatest {r | ∃ O : Set V, floodRounds G O S = r} (m : ℕ∞) ↔
      IsGreatest {k : ℕ | ∃ f : pathGraph (k + 1) ↪g G, f 0 ∈ S ∧ ∀ i, i ≠ 0 → f i ∉ S} m) ∧
    (Nonempty V → ∀ m : ℕ,
      (IsGreatest {r | ∃ O S : Set V, floodRounds G O S = r} (m : ℕ∞) ↔
        IsGreatest {k : ℕ | Nonempty (pathGraph (k + 1) ↪g G)} m) ∧
      (IsGreatest {r | ∃ (O : Set V) (s : V), floodRounds G O {s} = r} (m : ℕ∞) ↔
        IsGreatest {k : ℕ | Nonempty (pathGraph (k + 1) ↪g G)} m)) ∧
    (Finite V →
      (∀ S : Set V, S.Nonempty → ∃ m : ℕ, IsGreatest
        {k : ℕ | ∃ f : pathGraph (k + 1) ↪g G, f 0 ∈ S ∧ ∀ i, i ≠ 0 → f i ∉ S} m) ∧
      (Nonempty V → ∃ m : ℕ, IsGreatest {k : ℕ | Nonempty (pathGraph (k + 1) ↪g G)} m))

/-- A flood without rounds exists on one vertex, but a path with one edge does not. -/
private theorem path_rejected : ¬ pathArena.{u}.Law zero := by
  intro h
  obtain ⟨f, -⟩ := ((h (⊥ : SimpleGraph PUnit.{u + 1})).1 Set.univ Set.univ_nonempty 1).1
    ⟨∅, by
      change floodRounds _ _ _ = ((0 : ℕ) : ℕ∞)
      simp [floodRounds, flood, floodStep]⟩
  exact absurd (f.injective (Subsingleton.elim (f 0) (f 1))) (by decide)

def pathFamily : Registration pathArena.{u}
    (type_of% (@max_flood_rounds_eq_longest_induced_path.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@max_flood_rounds_eq_longest_induced_path.{u}, zero, path_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ path_rejected
  dependence := depends

def pathRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@max_flood_rounds_eq_longest_induced_path.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Distances.FloodRoundsInducedPath.max_flood_rounds_eq_longest_induced_path.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Distances.FloodRoundsInducedPath.pathFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pathArena.{u}⟩
  objectArena := .source ⟨pathArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pathArena.{u} ⟨pathFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.FloodRoundsInducedPath
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "body", "body", "fn", "arg", "arg", "body",
        "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Distances.FloodRoundsInducedPath
