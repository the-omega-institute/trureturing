/- GID: D5/S3/Topology/StableCategory/FacetIntersections/ForestCompression
   generality: I
   mirror-B: D5/B/S3/Topology/StableCategory/FacetIntersections/ForestCompression
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Connected traces on a forest of proper facet intersections give stable categorical two-covers. -/

import D5.S3.Combinatorics.Graph.Walks.ForestPacking
import D5.S3.Topology.StableCategory.FacetIntersections.FacetIntersectionCover

/-! Compress a poset whose base comparability graph is a forest and whose
maximal points have connected lower traces on that forest. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.FacetIntersections.ForestCompression

open SimpleGraph SimpleGraph.ForestPacking Relation
open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover

universe u v

variable {P : Type u} [PartialOrder P]

private theorem exists_nonisolated_leaf {N : Type v} [Finite N]
    {G : SimpleGraph N} (forest : G.IsAcyclic) (edge : ∃ x y, G.Adj x y) :
    ∃ x y, G.Adj x y ∧ (G.neighborSet x).Subsingleton := by
  have : Nonempty G.support := by
    obtain ⟨x, y, hxy⟩ := edge
    exact ⟨⟨x, hxy.left_mem_support⟩⟩
  obtain ⟨x, leaf⟩ := exists_leaf_of_finite_forest (forest.induce G.support)
  obtain ⟨y, hxy⟩ := x.property
  refine ⟨x.val, y, hxy, ?_⟩
  intro a ha b hb
  let a' : G.support := ⟨a, ⟨x.val, (show G.Adj x.val a from ha).symm⟩⟩
  let b' : G.support := ⟨b, ⟨x.val, (show G.Adj x.val b from hb).symm⟩⟩
  exact congrArg Subtype.val (leaf (x := a') (y := b') ha hb)

private theorem fence_restrict_trans {S T U : Set P}
    (r : S →o T) (q : T →o U)
    (hr : EqvGen (· ≤ ·) (OrderEmbedding.subtype S).toOrderHom
      ((OrderEmbedding.subtype T).toOrderHom.comp r))
    (hq : EqvGen (· ≤ ·) (OrderEmbedding.subtype T).toOrderHom
      ((OrderEmbedding.subtype U).toOrderHom.comp q)) :
    EqvGen (· ≤ ·) (OrderEmbedding.subtype S).toOrderHom
      ((OrderEmbedding.subtype U).toOrderHom.comp (q.comp r)) := by
  exact .trans _ _ _ hr
    (map_fence (fun f : T →o P => f.comp r)
      (fun _ _ h => .rel _ _ (fun x => OrderHom.le_def.mp h (r x))) hq)

private def trace {N : Type v} (base : N ↪ P) (p : P) : Set N :=
  {x | base x < p}

private theorem remove_base_leaf {N : Type v} (S : Set P) (base : N ↪ P)
    (G : SimpleGraph N)
    (inside : ∀ x, base x ∈ S)
    (maximal : ∀ ⦃p q : P⦄, p ∈ S → p ∉ Set.range base → q ∈ S → ¬ p < q)
    (adj : ∀ x y, G.Adj x y ↔ base x < base y ∨ base y < base x)
    (connected : ∀ p ∈ S, p ∉ Set.range base → trace base p = ∅ ∨
      IsSubtreeSet G (trace base p))
    {x y : N} (hxy : G.Adj x y) (leaf : (G.neighborSet x).Subsingleton) :
    let W := ({x}ᶜ : Set N)
    let base' : W ↪ P := (Function.Embedding.subtype _).trans base
    let T := {p ∈ S | p ≠ base x ∧ ¬ (p ∉ Set.range base ∧ trace base p = {x})}
    (∀ z, base' z ∈ T) ∧
    (∀ ⦃p q : P⦄, p ∈ T → p ∉ Set.range base' → q ∈ T → ¬ p < q) ∧
    (∀ p ∈ T, p ∉ Set.range base' → trace base' p = ∅ ∨
      IsSubtreeSet (G.induce W) (trace base' p)) ∧
    ∃ r : S →o T,
      (∀ t : T, r ⟨t.val, t.property.1⟩ = t) ∧
      EqvGen (· ≤ ·) (OrderEmbedding.subtype S).toOrderHom
        ((OrderEmbedding.subtype T).toOrderHom.comp r) := by
  classical
  dsimp only
  let W := ({x}ᶜ : Set N)
  let base' : W ↪ P := (Function.Embedding.subtype _).trans base
  let A := {p : P | p ∉ Set.range base ∧ trace base p = {x}}
  let S' := {p ∈ S | p ∉ A}
  let T := {p ∈ S | p ≠ base x ∧ p ∉ A}
  change (∀ z, base' z ∈ T) ∧
    (∀ ⦃p q : P⦄, p ∈ T → p ∉ Set.range base' → q ∈ T → ¬ p < q) ∧
    (∀ p ∈ T, p ∉ Set.range base' → trace base' p = ∅ ∨
      IsSubtreeSet (G.induce W) (trace base' p)) ∧
    ∃ r : S →o T, (∀ t : T, r ⟨t.val, t.property.1⟩ = t) ∧
      EqvGen (· ≤ ·) (OrderEmbedding.subtype S).toOrderHom
        ((OrderEmbedding.subtype T).toOrderHom.comp r)
  have outsideA (z : N) : base z ∉ A := fun h => h.1 ⟨z, rfl⟩
  have apex {p : P} (hp : p ∈ T) (hn : p ∉ Set.range base') :
      p ∉ Set.range base := by
    rintro ⟨z, rfl⟩
    exact hn ⟨⟨z, fun hz => hp.2.1 (congrArg base (Set.mem_singleton_iff.mp hz))⟩, rfl⟩
  refine ⟨fun z => ⟨inside z.val, fun h => z.property (Set.mem_singleton_iff.mpr
    (base.injective h)), outsideA z.val⟩,
    by
      intro p q hp hn hq
      exact maximal hp.1 (apex hp hn) hq.1, ?_, ?_⟩
  · intro p hp hn
    rcases connected p hp.1 (apex hp hn) with he | hc
    · left
      exact Set.eq_empty_iff_forall_notMem.mpr fun z hz =>
        Set.notMem_empty z.val (he ▸ (show z.val ∈ trace base p from hz))
    · exact Or.inr (hc.remove_leaf leaf (fun h => hp.2.2 ⟨apex hp hn, h⟩))
  · have pivotS' : base x ∈ S' := ⟨inside x, outsideA x⟩
    have downApex {p : P} (hp : p ∈ A) : base x < p := by
      change x ∈ trace base p
      rw [hp.2]
      exact Set.mem_singleton x
    let lower (p : S) : S' :=
      if h : p.val ∈ A then ⟨base x, pivotS'⟩ else ⟨p.val, p.property, h⟩
    have lower_mono : Monotone lower := by
      intro p q hpq
      by_cases eq : p = q
      · exact eq ▸ le_rfl
      have hpq' : p.val < q.val := lt_of_le_of_ne hpq (fun h => eq (Subtype.ext h))
      have hp : p.val ∉ A := fun h =>
        maximal p.property h.1 q.property hpq'
      by_cases hq : q.val ∈ A
      · have hb : p.val ∈ Set.range base := by
          by_contra h
          exact maximal p.property h q.property hpq'
        obtain ⟨z, hz⟩ := hb
        have ht : z ∈ trace base q.val := by
          change base z < q.val
          rw [hz]
          exact hpq'
        have hzx : z = x := Set.mem_singleton_iff.mp (hq.2 ▸ ht)
        change (lower p).val ≤ (lower q).val
        simp only [lower, dite_eq_right hp, dite_eq_left hq]
        rw [← hz, hzx]
      · change (lower p).val ≤ (lower q).val
        simpa only [lower, dite_eq_right hp, dite_eq_right hq] using (show p.val ≤ q.val from hpq)
    let r₀ : S →o S' := ⟨lower, lower_mono⟩
    let yT : T := ⟨base y, inside y, fun h => hxy.ne (base.injective h).symm, outsideA y⟩
    let fold (p : S') : T :=
      if h : p.val = base x then yT else ⟨p.val, p.property.1, h, p.property.2⟩
    have below {p : S'} (hp : p.val < base x) : p.val = base y := by
      have hb : p.val ∈ Set.range base := by
        by_contra h
        exact maximal p.property.1 h (inside x) hp
      obtain ⟨z, hz⟩ := hb
      rw [← hz] at hp ⊢
      exact congrArg base (leaf ((adj x z).2 (Or.inr hp)) hxy)
    have upper {p : S'} (hp : base x < p.val) : base y ≤ p.val := by
      by_cases hb : p.val ∈ Set.range base
      · obtain ⟨z, hz⟩ := hb
        rw [← hz] at hp ⊢
        exact (congrArg base (leaf hxy ((adj x z).2 (Or.inl hp)))).le
      · have hx : x ∈ trace base p.val := hp
        rcases connected p.val p.property.1 hb with he | hc
        · exact (Set.notMem_empty x (he ▸ hx)).elim
        obtain ⟨z, hz, hxz⟩ := hc.exists_neighbor hx
          (fun h => p.property.2 ⟨hb, h⟩)
        have hy : y ∈ trace base p.val := leaf hxz hxy ▸ hz
        exact (show base y < p.val from hy).le
    have fold_mono : Monotone fold := by
      intro p q hpq
      by_cases eq : p = q
      · exact eq ▸ le_rfl
      have hpq' : p.val < q.val := lt_of_le_of_ne hpq (fun h => eq (Subtype.ext h))
      by_cases hp : p.val = base x
      · have hq : q.val ≠ base x := fun h => eq (Subtype.ext (hp.trans h.symm))
        change (fold p).val ≤ (fold q).val
        simpa only [fold, dite_eq_left hp, dite_eq_right hq] using upper (hp ▸ hpq')
      · by_cases hq : q.val = base x
        · have he := below (hq ▸ hpq')
          change (fold p).val ≤ (fold q).val
          simp only [fold, dite_eq_right hp, dite_eq_left hq, yT]
          exact he.le
        · change (fold p).val ≤ (fold q).val
          simpa only [fold, dite_eq_right hp, dite_eq_right hq] using (show p.val ≤ q.val from hpq)
    let r₁ : S' →o T := ⟨fold, fold_mono⟩
    refine ⟨r₁.comp r₀, ?_, fence_restrict_trans r₀ r₁ ?_ ?_⟩
    · intro t
      apply Subtype.ext
      change (fold (lower ⟨t.val, t.property.1⟩)).val = t.val
      simp [lower, fold, t.property.2.1, t.property.2.2]
    · apply EqvGen.symm
      apply EqvGen.rel
      intro p
      change (lower p).val ≤ p.val
      by_cases h : p.val ∈ A
      · simpa only [lower, dite_eq_left h] using (downApex h).le
      · simp [lower, h]
    · rcases (adj x y).mp hxy with h | h
      · apply EqvGen.rel
        intro p
        change p.val ≤ (fold p).val
        by_cases hp : p.val = base x
        · simpa only [fold, dite_eq_left hp, yT, hp] using h.le
        · simp [fold, hp]
      · apply EqvGen.symm
        apply EqvGen.rel
        intro p
        change (fold p).val ≤ p.val
        by_cases hp : p.val = base x
        · simpa only [fold, dite_eq_left hp, yT, hp] using h.le
        · simp [fold, hp]

private theorem compress_aux (n : ℕ) :
    ∀ {N : Type v} [Fintype N], Fintype.card N = n →
    ∀ (S : Set P) (base : N ↪ P) (G : SimpleGraph N),
    (∀ x, base x ∈ S) →
    (∀ ⦃p q : P⦄, p ∈ S → p ∉ Set.range base → q ∈ S → ¬ p < q) →
    (∀ x y, G.Adj x y ↔ base x < base y ∨ base y < base x) →
    G.IsAcyclic →
    (∀ p ∈ S, p ∉ Set.range base → trace base p = ∅ ∨ IsSubtreeSet G (trace base p)) →
    ∃ (T : Set P) (hTS : T ⊆ S) (r : S →o T),
      (∀ t : T, r ⟨t.val, hTS t.property⟩ = t) ∧
      (∀ ⦃a b c : T⦄, a < b → b < c → False) ∧
      EqvGen (· ≤ ·) (OrderEmbedding.subtype S).toOrderHom
        ((OrderEmbedding.subtype T).toOrderHom.comp r) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro N _ hn S base G inside maximal adj forest connected
    by_cases edge : ∃ x y, G.Adj x y
    · obtain ⟨x, y, hxy, leaf⟩ := exists_nonisolated_leaf forest edge
      let W := ({x}ᶜ : Set N)
      let base' : W ↪ P := (Function.Embedding.subtype _).trans base
      let U := {p ∈ S | p ≠ base x ∧ ¬ (p ∉ Set.range base ∧ trace base p = {x})}
      let : Fintype W := Fintype.ofFinite W
      have smaller : Fintype.card W < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := x) (by simp [W])
      obtain ⟨inU, maxU, connU, r, fixR, fenceR⟩ :=
        remove_base_leaf S base G inside maximal adj connected hxy leaf
      have adjU (a b : W) : (G.induce W).Adj a b ↔
          base' a < base' b ∨ base' b < base' a := adj a.val b.val
      obtain ⟨T, hTU, q, fixQ, height, fenceQ⟩ :=
        ih (Fintype.card W) smaller rfl U base' (G.induce W)
          inU maxU adjU (forest.induce W) connU
      refine ⟨T, fun _ ht => (hTU ht).1, q.comp r, ?_, height,
        fence_restrict_trans r q fenceR fenceQ⟩
      intro t
      change q (r ⟨t.val, (hTU t.property).1⟩) = t
      rw [fixR ⟨t.val, hTU t.property⟩]
      exact fixQ t
    · refine ⟨S, le_rfl, OrderHom.id, fun _ => rfl, ?_, .refl _⟩
      intro a b c hab hbc
      have ha : a.val ∈ Set.range base := by
        by_contra h
        exact maximal a.property h b.property hab
      have hb : b.val ∈ Set.range base := by
        by_contra h
        exact maximal b.property h c.property hbc
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      exact edge ⟨x, y, (adj x y).2 (Or.inl (hx.symm ▸ hy.symm ▸ (show a.val < b.val from hab)))⟩

/-- A finite forest of base points with connected apex traces retracts through
a finite order fence to a subposet of height at most two. Points outside
the base are assumed maximal in the given subposet. -/
theorem exists_height_two_retract {N : Type v} [Finite N]
    (S : Set P) (base : N ↪ P) (G : SimpleGraph N)
    (inside : ∀ x, base x ∈ S)
    (maximal : ∀ ⦃p q : P⦄, p ∈ S → p ∉ Set.range base → q ∈ S → ¬ p < q)
    (adj : ∀ x y, G.Adj x y ↔ base x < base y ∨ base y < base x)
    (forest : G.IsAcyclic)
    (connected : ∀ p ∈ S, p ∉ Set.range base →
      {x | base x < p} = ∅ ∨ IsSubtreeSet G {x | base x < p}) :
    ∃ (T : Set P) (hTS : T ⊆ S) (r : S →o T),
      (∀ t : T, r ⟨t.val, hTS t.property⟩ = t) ∧
      (∀ ⦃a b c : T⦄, a < b → b < c → False) ∧
      EqvGen (· ≤ ·) (OrderEmbedding.subtype S).toOrderHom
        ((OrderEmbedding.subtype T).toOrderHom.comp r) := by
  let := Fintype.ofFinite N
  exact compress_aux (Fintype.card N) rfl S base G inside maximal adj forest connected



section FacetIntersections

noncomputable local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X

open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (HasCategoricalCover)
open D5.S3.Geometry.FiniteSimplicialJoin (Space)
open OrdinarySubdivisionTransfer (finiteSpaceSubdivision)
open FacetIntersectionCover (lowerRegion intersectionPoset)
open private closure le_closeFace from
  D5.S3.Topology.StableCategory.FacetIntersections.FacetIntersectionCover

/-- The undirected graph of strictly comparable elements of a poset. -/
abbrev comparabilityGraph (Q : Type*) [PartialOrder Q] : SimpleGraph Q :=
  SimpleGraph.fromRel (· < ·)

private theorem comparabilityGraph_adj {Q : Type*} [PartialOrder Q] (a b : Q) :
    (comparabilityGraph Q).Adj a b ↔ a < b ∨ b < a :=
  ⟨And.right, fun h => ⟨h.elim (fun h => h.ne) (fun h => h.ne.symm), h⟩⟩

/-- If the proper intersections of at least three vertices form a forest
and each maximal face has an empty or connected trace there, a finite
complex with contractible realization has a categorical lower two-cover
at some ordinary subdivision depth. -/
theorem has_stable_two_cover_of_forest_facet_intersections
    {X : Type} [Finite X] (L : PreAbstractSimplicialComplex X)
    [ContractibleSpace (Space L)]
    (forest : let Q := intersectionPoset {f : Face L | IsMax f}
      let N := {s : Face L // s ∈ Q ∧ 3 ≤ s.val.card ∧ ¬ IsMax s}
      (comparabilityGraph N).IsAcyclic)
    (connected : let Q := intersectionPoset {f : Face L | IsMax f}
      let N := {s : Face L // s ∈ Q ∧ 3 ≤ s.val.card ∧ ¬ IsMax s}
      ∀ f : Face L, IsMax f → 3 ≤ f.val.card →
        {s : N | s.val < f} = ∅ ∨ IsSubtreeSet (comparabilityGraph N) {s : N | s.val < f}) :
    ∃ depth : ℕ, let S := finiteSpaceSubdivision (Face L) (depth + 2)
      @HasCategoricalCover S.1 S.2 2 := by
  classical
  let F : Set (Face L) := {f | IsMax f}
  let Q := intersectionPoset F
  let S : Set (Face L) := {s | s ∈ Q ∧ 3 ≤ s.val.card}
  let N := {s : Face L // s ∈ Q ∧ 3 ≤ s.val.card ∧ ¬ IsMax s}
  let base : N ↪ Face L := Function.Embedding.subtype _
  have apex {f : Face L} (hf : f ∈ S) (hn : f ∉ Set.range base) : IsMax f := by
    by_contra h
    exact hn ⟨⟨f, hf.1, hf.2, h⟩, rfl⟩
  obtain ⟨T, _, r, _, height, compression⟩ :=
    exists_height_two_retract S base (comparabilityGraph N)
      (fun x => ⟨x.property.1, x.property.2.1⟩)
      (by
        intro p q hp hn _ hpq
        exact hpq.not_ge (apex hp hn hpq.le))
      (comparabilityGraph_adj (Q := N)) forest
      (fun f hf hn => connected f (apex hf hn) hf.2)
  have hull (s : Face L) : s ∈ lowerRegion F := by
    obtain ⟨f, hsf, hf⟩ := Finite.exists_le_maximal (p := fun _ : Face L => True)
      (a := s) trivial
    exact ⟨f, (fun _ h => hf.2 trivial h), hsf⟩
  let closed : Face L →o Face L := (closure F).comp ⟨fun s => ⟨s, hull s⟩, fun _ _ h => h⟩
  have le_closed (s : Face L) : s ≤ closed s := le_closeFace F ⟨s, hull s⟩
  let colour (s : Face L) : Bool := decide (3 ≤ (closed s).val.card)
  let High := {s : Face L | colour s = true}
  let Low := {s : Face L | (!colour s) = true}
  let B := {s : Face L | s.val.card < 3}
  let liftHigh : High →o S :=
    ⟨fun s => ⟨closed s.val, ⟨⟨s.val, hull s.val⟩, rfl⟩, of_decide_eq_true s.property⟩,
      fun _ _ h => closed.monotone h⟩
  let blue : Low →o B :=
    ⟨fun s => ⟨closed s.val, Nat.lt_of_not_ge (fun h => by
      have hc : (!colour s.val) = true := s.property
      simp [colour, h] at hc)⟩, fun _ _ h => closed.monotone h⟩
  let intoT : T →o Face L := (OrderEmbedding.subtype T).toOrderHom
  let intoB : B →o Face L := (OrderEmbedding.subtype B).toOrderHom
  have redClosure : EqvGen (· ≤ ·) (OrderEmbedding.subtype High).toOrderHom
      ((OrderEmbedding.subtype S).toOrderHom.comp liftHigh) :=
    .rel _ _ fun s => le_closed s.val
  have redCompress : EqvGen (· ≤ ·) ((OrderEmbedding.subtype S).toOrderHom.comp liftHigh)
      (intoT.comp (r.comp liftHigh)) :=
    map_fence (fun f : S →o Face L => f.comp liftHigh)
      (fun _ _ h => .rel _ _ (fun s => OrderHom.le_def.mp h (liftHigh s))) compression
  have blueFence : EqvGen (· ≤ ·) (OrderEmbedding.subtype Low).toOrderHom (intoB.comp blue) :=
    .rel _ _ fun s => le_closed s.val
  have card_lt {s t : Face L} (h : s < t) : s.val.card < t.val.card :=
    Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨h.le, fun eq => h.ne (Subtype.ext eq)⟩)
  have blueHeight {a b c : B} (hab : a < b) (hbc : b < c) : False := by
    have positive := Finset.card_pos.mpr (L.isRelLowerSet_faces a.val.property).1
    have first := card_lt (show a.val < b.val from hab)
    have second := card_lt (show b.val < c.val from hbc)
    have atLeastTwo : 2 ≤ b.val.val.card :=
      Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.succ_le_of_lt positive) first)
    have atLeastThree : 3 ≤ c.val.val.card :=
      Nat.succ_le_of_lt (lt_of_le_of_lt atLeastTwo second)
    exact (Nat.not_lt_of_ge atLeastThree) c.property
  exact MarkedNerveGraphAbsorption.hasCategoricalCover_of_height_two_factors L colour
    (r.comp liftHigh) intoT blue intoB (.trans _ _ _ redClosure redCompress) blueFence
    (fun {_ _ _} h₁ h₂ => height h₁ h₂) (fun {_ _ _} h₁ h₂ => blueHeight h₁ h₂)


end FacetIntersections

end D5.S3.Topology.StableCategory.FacetIntersections.ForestCompression
