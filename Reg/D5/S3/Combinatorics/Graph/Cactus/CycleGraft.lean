import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.Cactus.CycleGraft

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.Cactus.CycleGraft
open LeanInformationAudit
open scoped BigOperators

namespace Reg.D5.S3.Combinatorics.Graph.Cactus.CycleGraft

private abbrev GapParams := Σ _ : ℕ, Σ _ : ℕ, ℕ

private abbrev gapSignature : Signature where
  Params := GapParams
  State _ := List ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def gapReadout (p : GapParams) (gaps : List ℕ) : ℕ :=
  (p.1^2/4) * (1 + (p.2.1 + p.2.2).choose 2 + (gaps.map (fun j => j.choose 2)).sum)

private def gapActual : Realization gapSignature :=
  realize gapSignature (fun _ p gaps => gapReadout p gaps) (fun e => nomatch e)

private def gapZero : Realization gapSignature :=
  realize gapSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev gapArena : Arena where
  signature := gapSignature
  Law S := ∀ (k r s δ : ℕ) (gaps : List ℕ), 0 < r → 0 < s → r ≤ δ →
    k = r + s + gaps.sum →
    ((∃ j, 0 < j ∧ gaps = [j]) ∨
     (∃ j ∈ gaps, δ ≤ j) ∨
     (∃ p w, 0 < p ∧ 0 < w ∧ gaps = [p, w] ∧ δ ≤ p + w ∧ δ ≤ s)) →
    k.choose 2 * (r * s) < S.readout () ⟨k, r, s⟩ gaps

private theorem gapZeroFails : ¬ gapArena.Law gapZero := by
  intro h
  have hbad := h 3 1 1 1 [1] (by decide) (by decide) (by decide) rfl
    (Or.inl ⟨1, by decide, rfl⟩)
  change 3 < 0 at hbad
  omega

def gapFamily : Registration gapArena (type_of% @strict_cycle_gap) where
  actual := gapActual
  bridge := Iff.rfl
  variation := ⟨strict_cycle_gap, gapZero, gapZeroFails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨gapZero, fun other h => (h (Subsingleton.elim other role)).elim, rfl,
        gapZeroFails⟩
    · exact fun role => nomatch role
  dependence := by
    intro role
    refine ⟨⟨3, 1, 1⟩, [1], [2], ?_⟩
    change gapReadout ⟨3, 1, 1⟩ [1] ≠ gapReadout ⟨3, 1, 1⟩ [2]
    decide

def gapRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@strict_cycle_gap) (Realization gapSignature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Cactus.CycleGraft.gapUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Cactus.CycleGraft.gapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨gapArena⟩
  objectArena := .source ⟨gapArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gapArena ⟨gapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gapSignature (fun _ p gaps => gapReadout p gaps) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Cactus.CycleGraft
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

universe u

private abbrev graftSignature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def graftActual : Realization graftSignature :=
  realize graftSignature (fun _ v y => v * y) (fun e => nomatch e)

private def graftZero : Realization graftSignature :=
  realize graftSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev graftArena : Arena where
  signature := graftSignature
  Law S := ∀ {ι : Type u} (marks : Finset ι) (weight : ι → ℕ)
    (k δ : ℕ) (r s : ι → ℕ) (gaps : ι → List ℕ)
    (A : List Bool) (v y : ℕ)
    (_hweight : ∃ i ∈ marks, 0 < weight i)
    (_hr : ∀ i ∈ marks, 0 < r i) (_hs : ∀ i ∈ marks, 0 < s i)
    (_hrδ : ∀ i ∈ marks, r i ≤ δ)
    (_hk : ∀ i ∈ marks, k = r i + s i + (gaps i).sum)
    (_hother : ∀ i ∈ marks,
      (∃ j, 0 < j ∧ gaps i = [j]) ∨
      (∃ j ∈ gaps i, δ ≤ j) ∨
      (∃ p w, 0 < p ∧ 0 < w ∧ gaps i = [p, w] ∧ δ ≤ p + w ∧ δ ≤ s i))
    (_hk3 : 3 ≤ k) (_hδ : δ ≤ k)
    (_hu : 0 < chainExcess (k.choose 2) (k.choose 2 - k^2/4) A)
    (_huv : chainExcess (k.choose 2) (k.choose 2 - k^2/4) A ≤ v),
    let q := k.choose 2
    let c := q - k^2/4
    let T i := 1 + (r i + s i).choose 2 + ((gaps i).map (fun j => j.choose 2)).sum
    let x := q + ∑ i ∈ marks, weight i * T i
    let z := q - δ * (k - δ) + ∑ i ∈ marks, weight i * (T i - r i * s i)
    let u := chainExcess q c A
    (chainExcess q c A.reverse + (c + 1) ^ A.count true * v) * min x y <
      u * x + S.readout () v y + u * v * z

private theorem graftZeroFails : ¬ graftArena.{u}.Law graftZero := by
  intro h
  have hbad := h ({⟨()⟩} : Finset (ULift.{u} Unit)) (fun _ => 1) 3 1
    (fun _ => 1) (fun _ => 1) (fun _ => [1]) [false] 1 10
    ⟨⟨()⟩, by simp, by decide⟩ (fun _ _ => by decide) (fun _ _ => by decide)
    (fun _ _ => by decide) (fun _ _ => rfl)
    (fun _ _ => Or.inl ⟨1, by decide, rfl⟩) (by decide) (by decide) (by decide) (by decide)
  norm_num [graftZero, realize, chainExcess, Nat.choose_succ_succ] at hbad

def graftFamily : Registration graftArena.{u} (type_of% @strict_graft_of_marked_gaps.{u}) where
  actual := graftActual
  bridge := Iff.rfl
  variation := ⟨strict_graft_of_marked_gaps, graftZero, graftZeroFails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨graftZero, fun other h => (h (Subsingleton.elim other role)).elim, rfl,
        graftZeroFails⟩
    · exact fun role => nomatch role
  dependence := by
    intro role
    refine ⟨1, 0, 1, ?_⟩
    exact Nat.zero_ne_one

private abbrev GraphParams := Σ V : Type u, Σ _ : SimpleGraph V, V

private abbrev graphSignature : Signature where
  Params := GraphParams.{u}
  State p := Set p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def graphActual : Realization graphSignature.{u} :=
  realize graphSignature (fun _ p L => Nat.card (RootedSets p.2.1 p.2.2 L))
    (fun e => nomatch e)

private def graphZero : Realization graphSignature.{u} :=
  realize graphSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev rootedArena : Arena where
  signature := graphSignature.{u}
  Law S := ∀ {V : Type u} (G : SimpleGraph V) (a : V) (L R : Set V),
    a ∈ L → a ∈ R →
    (∀ ⦃u⦄, u ∈ L → u ∈ R → u = a) →
    (∀ ⦃u v⦄, u ∈ L → v ∈ R → G.Adj u v → u = a ∨ v = a) →
    Nat.card (RootedSets G a (L ∪ R)) =
      S.readout () ⟨V, G, a⟩ L * Nat.card (RootedSets G a R)

private abbrev connectedArena : Arena where
  signature := graphSignature.{u}
  Law S := ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (a : V) (L R : Set V),
    a ∈ L → a ∈ R →
    (∀ ⦃u⦄, u ∈ L → u ∈ R → u = a) →
    (∀ ⦃u v⦄, u ∈ L → v ∈ R → G.Adj u v → u = a ∨ v = a) →
    Nat.card (ConnectedSets G (L ∪ R)) =
      S.readout () ⟨V, G, a⟩ L * Nat.card (RootedSets G a R) +
      (Nat.card (ConnectedSets G (L \ {a})) + Nat.card (ConnectedSets G (R \ {a})))

private theorem singletonConnected {V : Type*} (G : SimpleGraph V) (a : V) :
    (G.induce ({a} : Set V)).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨⟨a, rfl⟩, fun y => ?_⟩
  have he : y = (⟨a, rfl⟩ : ↥({a} : Set V)) := Subtype.ext y.property
  exact he.symm ▸ SimpleGraph.Reachable.rfl

private theorem rootedSingleton {V : Type*} (G : SimpleGraph V) (a : V) :
    Nat.card (RootedSets G a {a}) = 1 := by
  have : Subsingleton (RootedSets G a {a}) :=
    ⟨fun S T => Subtype.ext (Set.Subset.antisymm
      (fun _ hx => (S.property.1 hx).symm ▸ T.property.2.1)
      (fun _ hx => (T.property.1 hx).symm ▸ S.property.2.1))⟩
  exact Nat.card_of_subsingleton ⟨{a}, Set.Subset.rfl, rfl, singletonConnected G a⟩

private theorem connectedSingleton {V : Type*} (G : SimpleGraph V) (a : V) :
    Nat.card (ConnectedSets G {a}) = 1 := by
  have hasRoot (S : ConnectedSets G {a}) : a ∈ S.val := by
    obtain ⟨x⟩ := S.property.2.nonempty
    have he : (x : V) = a := S.property.1 x.property
    have hx : (x : V) ∈ S.val := x.property
    rwa [he] at hx
  have : Subsingleton (ConnectedSets G {a}) :=
    ⟨fun S T => Subtype.ext (Set.Subset.antisymm
      (fun _ hx => (S.property.1 hx).symm ▸ hasRoot T)
      (fun _ hx => (T.property.1 hx).symm ▸ hasRoot S))⟩
  exact Nat.card_of_subsingleton ⟨{a}, Set.Subset.rfl, singletonConnected G a⟩

private theorem connectedEmpty {V : Type*} (G : SimpleGraph V) :
    Nat.card (ConnectedSets G ∅) = 0 := by
  have : IsEmpty (ConnectedSets G ∅) := ⟨fun S => by
    obtain ⟨x⟩ := S.property.2.nonempty
    exact S.property.1 x.property⟩
  exact Nat.card_of_isEmpty

private theorem graphDependence :
    ObservationalDependence graphSignature.{u} graphActual.{u} := by
  intro role
  let V := ULift.{u} Unit
  let a : V := ⟨()⟩
  let G : SimpleGraph V := ⊥
  refine ⟨⟨V, G, a⟩, ∅, {a}, ?_⟩
  change Nat.card (RootedSets G a ∅) ≠ Nat.card (RootedSets G a {a})
  have : IsEmpty (RootedSets G a ∅) := ⟨fun S => S.property.1 S.property.2.1⟩
  rw [Nat.card_of_isEmpty, rootedSingleton]
  exact Nat.zero_ne_one

private theorem rootedZeroFails : ¬ rootedArena.{u}.Law graphZero.{u} := by
  intro h
  let a : ULift.{u} Unit := ⟨()⟩
  let G : SimpleGraph (ULift.{u} Unit) := ⊥
  have hbad := h G a {a} {a} rfl rfl (fun _ ha _ => ha) (fun _ _ ha _ _ => Or.inl ha)
  change Nat.card (RootedSets G a ({a} ∪ {a})) = 0 * Nat.card (RootedSets G a {a}) at hbad
  rw [Set.union_self, rootedSingleton, Nat.zero_mul] at hbad
  exact Nat.one_ne_zero hbad

private theorem connectedZeroFails : ¬ connectedArena.{u}.Law graphZero.{u} := by
  intro h
  let a : ULift.{u} Unit := ⟨()⟩
  let G : SimpleGraph (ULift.{u} Unit) := ⊥
  have hbad := h G a {a} {a} rfl rfl (fun _ ha _ => ha) (fun _ _ ha _ _ => Or.inl ha)
  change Nat.card (ConnectedSets G ({a} ∪ {a})) =
    0 * Nat.card (RootedSets G a {a}) +
      (Nat.card (ConnectedSets G ({a} \ {a})) + Nat.card (ConnectedSets G ({a} \ {a}))) at hbad
  simp [connectedSingleton, connectedEmpty] at hbad

def rootedFamily : Registration rootedArena.{u} (type_of% @rooted_count_at_cut.{u}) where
  actual := graphActual
  bridge := Iff.rfl
  variation := ⟨rooted_count_at_cut, graphZero, rootedZeroFails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨graphZero, fun other h => (h (Subsingleton.elim other role)).elim, rfl,
        rootedZeroFails⟩
    · exact fun role => nomatch role
  dependence := graphDependence

def connectedFamily : Registration connectedArena.{u} (type_of% @connected_count_at_cut.{u}) where
  actual := graphActual
  bridge := Iff.rfl
  variation := ⟨connected_count_at_cut, graphZero, connectedZeroFails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨graphZero, fun other h => (h (Subsingleton.elim other role)).elim, rfl,
        connectedZeroFails⟩
    · exact fun role => nomatch role
  dependence := graphDependence

def graftRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@strict_graft_of_marked_gaps.{u}) (Realization graftSignature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Cactus.CycleGraft.graftUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Cactus.CycleGraft.graftFamily
  realizationSource := none
  generated := false
  arena := .source ⟨graftArena.{u}⟩
  objectArena := .source ⟨graftArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source graftArena.{u} ⟨graftFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize graftSignature (fun _ v y => v * y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Cactus.CycleGraft
    definition := none
    coordinates := #[9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def rootedRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@rooted_count_at_cut.{u}) (Realization graphSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Cactus.CycleGraft.rootedUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Cactus.CycleGraft.rootedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rootedArena.{u}⟩
  objectArena := .source ⟨rootedArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rootedArena.{u} ⟨rootedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize graphSignature.{u} (fun _ p L => Nat.card (RootedSets p.2.1 p.2.2 L)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Cactus.CycleGraft
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def connectedRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@connected_count_at_cut.{u}) (Realization graphSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Cactus.CycleGraft.connectedUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Cactus.CycleGraft.connectedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨connectedArena.{u}⟩
  objectArena := .source ⟨connectedArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source connectedArena.{u} ⟨connectedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize graphSignature.{u} (fun _ p L => Nat.card (RootedSets p.2.1 p.2.2 L)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Cactus.CycleGraft
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Cactus.CycleGraft
