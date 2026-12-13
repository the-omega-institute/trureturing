/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/LinkCopies
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/LinkCopies
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.Hall.Basic]
   utility: none
   digest: Four disjoint edges give the two terminal copies and the common five-edge link. -/

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import D5.S3.Combinatorics.Graph.Coloring.YoshidaFourMatching
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey

/-! Four disjoint edges give the two terminal copies and the common five-edge link. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen

open SimpleGraph Set YoshidaTargetRamsey

private abbrev Pair := Fin 4 × Bool
private abbrev Slots := Pair ⊕ Fin 5

private def fromPairs {n : ℕ} (edges : List (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun a b => (a, b) ∈ edges)

private instance {n : ℕ} (edges : List (Fin n × Fin n)) : DecidableRel (fromPairs edges).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

private def base {n : ℕ} : List (Fin (n + 8) × Fin (n + 8)) :=
  [(0, 1), (2, 3), (4, 5), (6, 7)]

private def starEdges : List (Fin 10 × Fin 10) := [(0, 8), (0, 9)] ++ base
private def pathsEdges : List (Fin 10 × Fin 10) := [(0, 8), (2, 9)] ++ base
private def residualEdges : List (Fin 9 × Fin 9) := (0, 8) :: base

/-- The six-edge target consisting of a four-vertex star and three isolated edges. -/
def starTarget := fromPairs starEdges
/-- The six-edge target consisting of two three-vertex paths and two isolated edges. -/
def pathsTarget := fromPairs pathsEdges
/-- The common five-edge subgraph, with its nine nonisolated vertices. -/
def residualTarget := fromPairs residualEdges

/-- Decidable adjacency in the star target. -/
instance : DecidableRel starTarget.Adj :=
  inferInstanceAs (DecidableRel (fromPairs starEdges).Adj)

/-- Decidable adjacency in the two-path target. -/
instance : DecidableRel pathsTarget.Adj :=
  inferInstanceAs (DecidableRel (fromPairs pathsEdges).Adj)

/-- Decidable adjacency in the common five-edge link. -/
instance : DecidableRel residualTarget.Adj :=
  inferInstanceAs (DecidableRel (fromPairs residualEdges).Adj)

private def place {n : ℕ} {V : Type*} {H : SimpleGraph V}
    (edges : List (Fin n × Fin n)) (f : Fin n ↪ V)
    (h : ∀ a b, (a, b) ∈ edges → H.Adj (f a) (f b)) : Copy (fromPairs edges) H :=
  ⟨⟨f, by
    rintro a b ⟨_, hab | hba⟩
    · exact h a b hab
    · exact H.adj_symm (h b a hba)⟩, f.injective⟩

private def fixedPlace {n k m : ℕ} {V : Type*} (p : Fin n ↪ (Fin k ⊕ Fin m))
    (a : Fin k ↪ V) (b : Fin m ↪ V) (h : ∀ i j, a i ≠ b j) : Fin n ↪ V :=
  p.trans ⟨Sum.elim a b, by
    rintro (i | i) (j | j) he
    · exact congrArg Sum.inl (a.injective he)
    · exact (h i j he).elim
    · exact (h j i he.symm).elim
    · exact congrArg Sum.inr (b.injective he)⟩

private theorem adj_pair {V : Type*} {H : SimpleGraph V}
    (f : Copy (matchingGraph 4) H) (i : Fin 4) : H.Adj (f (i, false)) (f (i, true)) :=
  f.toHom.map_adj ⟨rfl, Bool.false_ne_true⟩

private theorem extend_frame {H : SimpleGraph (Fin 13)} (f : Copy (matchingGraph 4) H) :
    ∃ e : Slots ↪ Fin 13, (∀ p, e (Sum.inl p) = f p) := by
  classical
  let S := Set.range f
  have hS : S.ncard = 8 := by
    exact (Set.ncard_range_of_injective f.injective).trans (by simp [Nat.card_eq_fintype_card, Fintype.card_prod])
  have hC : Sᶜ.ncard + S.ncard = 13 := by
    simpa [Nat.card_eq_fintype_card] using (Set.ncard_add_ncard_compl Sᶜ)
  obtain ⟨g, hg⟩ := vertices_in (show 5 ≤ Sᶜ.ncard by omega)
  refine ⟨⟨Sum.elim f g, ?_⟩, fun _ => rfl⟩
  rintro (i | i) (j | j) he
  · exact congrArg Sum.inl (f.injective he)
  · exact (hg j ((show f i = g j from he) ▸ Set.mem_range_self i)).elim
  · exact (hg i ((show f j = g i from he.symm) ▸ Set.mem_range_self j)).elim
  · exact congrArg Sum.inr (g.injective he)

private abbrev left (e : Slots ↪ Fin 13) (p : Pair) := e (Sum.inl p)
private abbrev right (e : Slots ↪ Fin 13) (u : Fin 5) := e (Sum.inr u)
private abbrev cross (H : SimpleGraph (Fin 13)) (e : Slots ↪ Fin 13) (p : Pair) (u : Fin 5) :=
  H.Adj (left e p) (right e u)

private theorem cross_ne (e : Slots ↪ Fin 13) (p : Pair) (u : Fin 5) :
    left e p ≠ right e u := fun h => Sum.inl_ne_inr (e.injective h)

private theorem opp_adj {R : SimpleGraph (Fin 13)} {b : Bool} {x y : Fin 13}
    (hne : x ≠ y) (h : ¬ (colorGraph R b).Adj x y) : (colorGraph R (!b)).Adj x y := by
  cases b
  · simpa [colorGraph, compl_adj, hne] using h
  · exact ⟨hne, h⟩

private theorem avail_opp {R D : SimpleGraph (Fin 13)} {b : Bool} {x y : Fin 13}
    (hne : x ≠ y) (h : ¬ (availableColor R D b).Adj x y) (hd : ¬ D.Adj x y) :
    (availableColor R D (!b)).Adj x y :=
  ⟨opp_adj hne (fun hc => h ⟨hc, hd⟩), hd⟩

private theorem choose_of_large {ι α : Type*} [Fintype ι] [Fintype α]
    (allowed : ι → Set α) (h : ∀ i, Fintype.card ι ≤ (allowed i).ncard) :
    ∃ f : ι ↪ α, ∀ i, f i ∈ allowed i := by
  classical
  obtain ⟨f, hi, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun i => (allowed i).toFinset)).mp (by
      intro s
      rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · simp
      · have hsub : (allowed i).toFinset ⊆ s.biUnion (fun j => (allowed j).toFinset) :=
          Finset.subset_biUnion_of_mem (fun j => (allowed j).toFinset) hi
        exact (Finset.card_le_univ s).trans
          ((by rw [← Set.ncard_coe_finset, Set.coe_toFinset]; exact h i :
            Fintype.card ι ≤ (allowed i).toFinset.card).trans
            (Finset.card_le_card hsub)))
  exact ⟨⟨f, hi⟩, fun i => Set.mem_toFinset.mp (hf i)⟩

private def sendTwo {α : Type*} [DecidableEq α] (a b x y : α) : Equiv.Perm α :=
  let p := Equiv.swap a x
  (Equiv.swap b (p.symm y)).trans p

private theorem sendTwo_first {α : Type*} [DecidableEq α] {a b x y : α}
    (hab : a ≠ b) (hxy : x ≠ y) : sendTwo a b x y a = x := by
  let p := Equiv.swap a x
  have hn : a ≠ p.symm y := by
    intro he
    have hh : p a = y := (p.eq_symm_apply).mp he
    exact hxy (by simpa [p] using hh)
  change p (Equiv.swap b (p.symm y) a) = x
  rw [Equiv.swap_apply_of_ne_of_ne hab hn]
  simp [p]

private theorem sendTwo_second {α : Type*} [DecidableEq α] (a b x y : α) :
    sendTwo a b x y b = y := by
  simp [sendTwo]

private def reindex (p : Equiv.Perm (Fin 4)) (flip : Fin 4 → Bool) : Pair ↪ Pair :=
  ⟨fun x => (p x.1, x.2 ^^ flip x.1), by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have e : i = j := p.injective (congrArg Prod.fst h)
    subst j
    have hb := congrArg Prod.snd h
    change (b ^^ flip i) = (c ^^ flip i) at hb
    congr 1
    cases b <;> cases c <;> cases flip i <;> simp_all⟩

private def auxLeft : Fin 8 ≃ Pair :=
  (finProdFinEquiv (m := 4) (n := 2)).symm.trans ((Equiv.refl _).prodCongr finTwoEquiv)

private def straightNine : Fin 9 ↪ Slots :=
  ⟨![.inl (0, false), .inl (0, true), .inl (1, false), .inl (1, true),
     .inl (2, false), .inl (2, true), .inl (3, false), .inl (3, true), .inr 0], by decide⟩

private def straightTen : Fin 10 ↪ Slots :=
  ⟨![.inl (0, false), .inl (0, true), .inl (1, false), .inl (1, true),
     .inl (2, false), .inl (2, true), .inl (3, false), .inl (3, true), .inr 0, .inr 1], by decide⟩

private def shifted (e : Slots ↪ Fin 13) (p : Equiv.Perm (Fin 4)) (flip : Fin 4 → Bool)
    (q : Equiv.Perm (Fin 5)) : Slots ↪ Fin 13 :=
  ((reindex p flip).sumMap q.toEmbedding).trans e

private theorem shifted_pair (H : SimpleGraph (Fin 13)) (e : Slots ↪ Fin 13)
    (hm : ∀ i, H.Adj (left e (i, false)) (left e (i, true)))
    (p : Equiv.Perm (Fin 4)) (flip : Fin 4 → Bool) (q : Equiv.Perm (Fin 5)) (i : Fin 4) :
    H.Adj (left (shifted e p flip q) (i, false)) (left (shifted e p flip q) (i, true)) := by
  change H.Adj (left e (p i, false ^^ flip i)) (left e (p i, true ^^ flip i))
  cases flip i
  · exact hm _
  · exact H.adj_symm (hm _)

private theorem residual_place (H : SimpleGraph (Fin 13)) (e : Slots ↪ Fin 13)
    (hm : ∀ i, H.Adj (left e (i, false)) (left e (i, true)))
    (h : cross H e (0, false) 0) : residualTarget ⊑ H := by
  refine ⟨place residualEdges (straightNine.trans e) ?_⟩
  intro a b hab
  simp [residualEdges, base, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact hm 0
  · exact hm 1
  · exact hm 2
  · exact hm 3

private theorem star_place (H : SimpleGraph (Fin 13)) (e : Slots ↪ Fin 13)
    (hm : ∀ i, H.Adj (left e (i, false)) (left e (i, true)))
    (h₀ : cross H e (0, false) 0) (h₁ : cross H e (0, false) 1) : starTarget ⊑ H := by
  refine ⟨place starEdges (straightTen.trans e) ?_⟩
  intro a b hab
  simp [starEdges, base, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h₀
  · exact h₁
  · exact hm 0
  · exact hm 1
  · exact hm 2
  · exact hm 3

private theorem paths_place (H : SimpleGraph (Fin 13)) (e : Slots ↪ Fin 13)
    (hm : ∀ i, H.Adj (left e (i, false)) (left e (i, true)))
    (h₀ : cross H e (0, false) 0) (h₁ : cross H e (1, false) 1) : pathsTarget ⊑ H := by
  refine ⟨place pathsEdges (straightTen.trans e) ?_⟩
  intro a b hab
  simp [pathsEdges, base, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h₀
  · exact h₁
  · exact hm 0
  · exact hm 1
  · exact hm 2
  · exact hm 3

private def bipartiteNine : Fin 9 ↪ Fin 5 ⊕ Fin 4 :=
  ⟨![.inr 0, .inl 0, .inl 2, .inr 1, .inl 3, .inr 2, .inl 4, .inr 3, .inl 1],
    by decide⟩

private theorem residual_bipartite (H : SimpleGraph (Fin 13)) (e : Slots ↪ Fin 13)
    (a : Fin 5 ↪ Pair) (b : Fin 4 ↪ Fin 5)
    (ha : cross H e (a 0) (b 0)) (hb : cross H e (a 1) (b 0))
    (hc : cross H e (a 2) (b 1)) (hd : cross H e (a 3) (b 2))
    (he : cross H e (a 4) (b 3)) : residualTarget ⊑ H := by
  let f := fixedPlace bipartiteNine (a.trans ((Function.Embedding.inl).trans e))
    (b.trans ((Function.Embedding.inr).trans e)) (fun i j => cross_ne e (a i) (b j))
  refine ⟨place residualEdges f ?_⟩
  intro x y hxy
  simp [residualEdges, base, Prod.mk.injEq] at hxy
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact H.adj_symm hb
  · exact H.adj_symm ha
  · exact hc
  · exact hd
  · exact he

private def bipartiteStar : Fin 10 ↪ Fin 6 ⊕ Fin 4 :=
  ⟨![.inr 0, .inl 0, .inl 3, .inr 1, .inl 4, .inr 2, .inl 5, .inr 3, .inl 1, .inl 2],
    by decide⟩

private theorem star_bipartite (H : SimpleGraph (Fin 13)) (e : Slots ↪ Fin 13)
    (a : Fin 6 ↪ Pair) (b : Fin 4 ↪ Fin 5)
    (h₀ : cross H e (a 0) (b 0)) (h₁ : cross H e (a 1) (b 0))
    (h₂ : cross H e (a 2) (b 0)) (h₃ : cross H e (a 3) (b 1))
    (h₄ : cross H e (a 4) (b 2)) (h₅ : cross H e (a 5) (b 3)) : starTarget ⊑ H := by
  let f := fixedPlace bipartiteStar (a.trans (Function.Embedding.inl.trans e))
    (b.trans (Function.Embedding.inr.trans e)) (fun i j => cross_ne e (a i) (b j))
  refine ⟨place starEdges f ?_⟩
  intro x y hxy
  simp [starEdges, base, Prod.mk.injEq] at hxy
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact H.adj_symm h₁
  · exact H.adj_symm h₂
  · exact H.adj_symm h₀
  · exact h₃
  · exact h₄
  · exact h₅

private def bipartitePaths : Fin 10 ↪ Fin 6 ⊕ Fin 4 :=
  ⟨![.inr 0, .inl 0, .inr 1, .inl 2, .inl 4, .inr 2, .inl 5, .inr 3, .inl 1, .inl 3],
    by decide⟩

private theorem paths_bipartite (H : SimpleGraph (Fin 13)) (e : Slots ↪ Fin 13)
    (a : Fin 6 ↪ Pair) (b : Fin 4 ↪ Fin 5)
    (h : ∀ i j, cross H e (a i) (b j)) : pathsTarget ⊑ H := by
  let f := fixedPlace bipartitePaths (a.trans (Function.Embedding.inl.trans e))
    (b.trans (Function.Embedding.inr.trans e)) (fun i j => cross_ne e (a i) (b j))
  refine ⟨place pathsEdges f ?_⟩
  intro x y hxy
  simp [pathsEdges, base, Prod.mk.injEq] at hxy
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact H.adj_symm (h 1 0)
  · exact H.adj_symm (h 3 1)
  · exact H.adj_symm (h 0 0)
  · exact H.adj_symm (h 2 1)
  · exact h 4 2
  · exact h 5 3

/-- After a graph of maximum degree three is reserved, a fresh five-edge link remains
provided that at most eleven edges were reserved. -/
theorem residual_after_degree_three (R D : SimpleGraph (Fin 13))
    (hcount : D.edgeSet.ncard ≤ 11) (hdegree : ∀ x, (D.neighborSet x).ncard ≤ 3) :
    ∃ b, residualTarget ⊑ availableColor R D b := by
  classical
  obtain ⟨b, ⟨m⟩⟩ := fourMatching_after_eleven R D hcount
  obtain ⟨e, he⟩ := extend_frame m
  let H := availableColor R D b
  have hm (i : Fin 4) : H.Adj (left e (i, false)) (left e (i, true)) := by
    simpa only [left, he] using adj_pair m i
  by_cases hhit : ∃ (p : Pair) (u : Fin 5), cross H e p u
  · obtain ⟨⟨i, c⟩, u, hu⟩ := hhit
    let p := Equiv.swap (0 : Fin 4) i
    let q := Equiv.swap (0 : Fin 5) u
    let f := shifted e p (fun _ => c) q
    refine ⟨b, residual_place H f (shifted_pair H e hm _ _ _) ?_⟩
    change cross H e (p 0, false ^^ c) (q 0)
    simpa [p, q] using hu
  · let H' := availableColor R D (!b)
    let good (u : Fin 5) : Set Pair := {p | cross H' e p u}
    have hgood (u : Fin 5) : 5 ≤ (good u).ncard := by
      let bad : Set Pair := {p | D.Adj (left e p) (right e u)}
      have hb : bad.ncard ≤ 3 := by
        apply le_trans _ (hdegree (right e u))
        exact Set.ncard_le_ncard_of_injOn (left e)
          (fun p hp => D.adj_symm hp) (fun _ _ _ _ h => Sum.inl_injective (e.injective h))
      have hpart : bad.ncard + badᶜ.ncard = 8 := by
        simpa [Nat.card_eq_fintype_card, Fintype.card_prod] using Set.ncard_add_ncard_compl bad
      have hsub : badᶜ ⊆ good u := fun p hp =>
        avail_opp (cross_ne e p u) (fun hh => hhit ⟨p, u, hh⟩) hp
      exact (show 5 ≤ badᶜ.ncard by omega).trans (Set.ncard_le_ncard hsub)
    let b' : Fin 4 ↪ Fin 5 := Fin.castLEEmb (by decide)
    let owners : Fin 5 → Fin 4 := ![0, 0, 1, 2, 3]
    obtain ⟨a, ha⟩ := choose_of_large (fun i => good (b' (owners i)))
      (fun i => by simpa only [Fintype.card_fin] using hgood (b' (owners i)))
    exact ⟨!b, residual_bipartite H' e a b' (ha 0) (ha 1) (ha 2) (ha 3) (ha 4)⟩

/-- The star target occurs in one color on thirteen vertices. -/
theorem star_ordinary : OrdinaryForces starTarget 13 := by
  classical
  intro R
  obtain ⟨b, ⟨m⟩⟩ := fourMatching_after_eleven R ⊥ (by simp)
  let H := colorGraph R b
  have hm' : matchingGraph 4 ⊑ H := ⟨(Copy.ofLE _ _ (by
    intro x y h
    exact h.1)).comp m⟩
  obtain ⟨m⟩ := hm'
  obtain ⟨e, he⟩ := extend_frame m
  have hm (i : Fin 4) : H.Adj (left e (i, false)) (left e (i, true)) := by
    simpa only [left, he] using adj_pair m i
  by_cases hhit : ∃ (p : Pair) (u v : Fin 5), u ≠ v ∧ cross H e p u ∧ cross H e p v
  · obtain ⟨⟨i, c⟩, u, v, huv, hu, hv⟩ := hhit
    let p := Equiv.swap (0 : Fin 4) i
    let q := sendTwo 0 1 u v
    let f := shifted e p (fun _ => c) q
    refine ⟨b, star_place H f (shifted_pair H e hm _ _ _) ?_ ?_⟩
    · change cross H e (p 0, false ^^ c) (q 0)
      simpa [p, q, sendTwo_first (by decide : (0 : Fin 5) ≠ 1) huv] using hu
    · change cross H e (p 0, false ^^ c) (q 1)
      simpa [p, q, sendTwo_second] using hv
  · let H' := colorGraph R (!b)
    let a : Fin 6 ↪ Pair := (Fin.castLEEmb (by decide : 6 ≤ 8)).trans auxLeft.toEmbedding
    let bad (i : Fin 6) : Set (Fin 5) := {u | cross H e (a i) u}
    have hb (i : Fin 6) : (bad i).ncard ≤ 1 :=
      (Set.ncard_le_one_iff).mpr fun {u v} hu hv =>
        by_contra fun hn => hhit ⟨a i, u, v, hn, hu, hv⟩
    let badCenter := bad 0 ∪ bad 1 ∪ bad 2
    have bc : badCenter.ncard ≤ 3 :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add (Set.ncard_union_le _ _) le_rfl)
      |>.trans (by have := hb 0; have := hb 1; have := hb 2; omega)
    have hp : badCenter.ncard + badCenterᶜ.ncard = 5 := by
      simpa [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl badCenter
    obtain ⟨u, hu⟩ : badCenterᶜ.Nonempty := (Set.ncard_pos).mp (by omega)
    have hu' : u ∉ bad 0 ∧ u ∉ bad 1 ∧ u ∉ bad 2 := by
      simpa [badCenter, not_or, and_assoc] using hu
    let tail (i : Fin 3) : Fin 6 := ⟨3 + i.val, by omega⟩
    let disallowed (i : Fin 3) : Set (Fin 5) := bad (tail i) ∪ {u}
    have disallowed_card (i : Fin 3) : (disallowed i).ncard ≤ 2 := by
      exact (Set.ncard_union_le _ _).trans (by simpa using Nat.add_le_add_right (hb (tail i)) 1)
    have allowed_card (i : Fin 3) : 3 ≤ (disallowed i)ᶜ.ncard := by
      have h := Set.ncard_add_ncard_compl (disallowed i)
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
      have := disallowed_card i
      omega
    obtain ⟨g, hg⟩ := choose_of_large (fun i => (disallowed i)ᶜ)
      (fun i => by simpa only [Fintype.card_fin] using allowed_card i)
    have hg' (i : Fin 3) : g i ∉ bad (tail i) ∧ g i ≠ u := by
      simpa [disallowed, not_or, and_comm] using hg i
    let q : Fin 4 ↪ Fin 5 := ⟨Fin.cases u g, by
      intro x y h
      induction x using Fin.cases <;> induction y using Fin.cases
      · rfl
      · exact ((hg' _).2 h.symm).elim
      · exact ((hg' _).2 h).elim
      · exact congrArg Fin.succ (g.injective h)⟩
    refine ⟨!b, star_bipartite H' e a q ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact opp_adj (cross_ne e _ _) hu'.1
    · exact opp_adj (cross_ne e _ _) hu'.2.1
    · exact opp_adj (cross_ne e _ _) hu'.2.2
    · exact opp_adj (cross_ne e _ _) (hg' 0).1
    · exact opp_adj (cross_ne e _ _) (hg' 1).1
    · exact opp_adj (cross_ne e _ _) (hg' 2).1

/-- If a relation has no two hits with distinct coordinates, all hits lie in one row
or all hits lie in one column. -/
private theorem row_or_column {A B : Type*} [Nonempty A] (hit : A → B → Prop)
    (h : ∀ i j u v, hit i u → hit j v → i = j ∨ u = v) :
    (∃ i, ∀ j u, hit j u → j = i) ∨ (∃ u, ∀ j v, hit j v → v = u) := by
  classical
  by_cases hx : ∃ i u, hit i u
  · obtain ⟨i, u, hi⟩ := hx
    by_cases hy : ∃ v, v ≠ u ∧ hit i v
    · obtain ⟨v, hv, hiv⟩ := hy
      refine Or.inl ⟨i, fun j w hj => ?_⟩
      rcases h j i w u hj hi with he | hw
      · exact he
      · exact (h j i u v (hw ▸ hj) hiv).resolve_right hv.symm
    · exact Or.inr ⟨u, fun j v hj =>
        (h j i v u hj hi).elim (fun he => by subst j; by_contra hn; exact hy ⟨v, hn, hj⟩) id⟩
  · exact Or.inl ⟨Classical.arbitrary A, fun j u hj => (hx ⟨j, u, hj⟩).elim⟩

/-- The two-path target occurs in one color on thirteen vertices. -/
theorem paths_ordinary : OrdinaryForces pathsTarget 13 := by
  classical
  intro R
  obtain ⟨b, ⟨m⟩⟩ := fourMatching_after_eleven R ⊥ (by simp)
  let H := colorGraph R b
  let H' := colorGraph R (!b)
  let m' : Copy (matchingGraph 4) H := (Copy.ofLE (availableColor R ⊥ b) H (fun _ _ h => h.1)).comp m
  obtain ⟨e, he⟩ := extend_frame m'
  have hm (i : Fin 4) : H.Adj (left e (i, false)) (left e (i, true)) := by
    simpa only [left, he] using adj_pair m' i
  by_cases hhit : ∃ (i j : Fin 4) (c d : Bool) (u v : Fin 5),
      i ≠ j ∧ u ≠ v ∧ cross H e (i, c) u ∧ cross H e (j, d) v
  · obtain ⟨i, j, c, d, u, v, hij, huv, hu, hv⟩ := hhit
    let p := sendTwo 0 1 i j
    let q := sendTwo 0 1 u v
    let flip (k : Fin 4) := if k = 0 then c else d
    let f := shifted e p flip q
    refine ⟨b, paths_place H f (shifted_pair H e hm _ _ _) ?_ ?_⟩
    · change cross H e (p 0, false ^^ flip 0) (q 0)
      simpa [p, q, flip, sendTwo_first (by decide : (0 : Fin 4) ≠ 1) hij,
        sendTwo_first (by decide : (0 : Fin 5) ≠ 1) huv] using hu
    · change cross H e (p 1, false ^^ flip 1) (q 1)
      simpa [p, q, flip, sendTwo_second] using hv
  · let hit (i : Fin 4) (u : Fin 5) := ∃ c, cross H e (i, c) u
    have h (i j u v) (hi : hit i u) (hj : hit j v) : i = j ∨ u = v := by
      obtain ⟨c, hc⟩ := hi
      obtain ⟨d, hd⟩ := hj
      by_cases h : i = j
      · exact Or.inl h
      · exact Or.inr (by_contra fun hn => hhit ⟨i, j, c, d, u, v, h, hn, hc, hd⟩)
    rcases row_or_column hit h with ⟨i, hi⟩ | ⟨u, hu⟩
    · let a : Fin 6 ↪ Pair := ⟨fun j =>
        let p := ((finProdFinEquiv (m := 3) (n := 2)).symm j)
        (i.succAbove p.1, finTwoEquiv p.2), by
          intro x y he
          apply (finProdFinEquiv (m := 3) (n := 2)).symm.injective
          exact Prod.ext (Fin.succAbove_right_injective (congrArg Prod.fst he))
            (finTwoEquiv.injective (congrArg Prod.snd he))⟩
      let q : Fin 4 ↪ Fin 5 := Fin.castLEEmb (by decide)
      refine ⟨!b, paths_bipartite H' e a q (fun j k => opp_adj (cross_ne e _ _) ?_)⟩
      intro hc
      exact Fin.succAbove_ne i _ (hi _ _ ⟨_, hc⟩)
    · let a : Fin 6 ↪ Pair := (Fin.castLEEmb (by decide : 6 ≤ 8)).trans auxLeft.toEmbedding
      let q : Fin 4 ↪ Fin 5 := ⟨u.succAbove, Fin.succAbove_right_injective⟩
      refine ⟨!b, paths_bipartite H' e a q (fun j k => opp_adj (cross_ne e _ _) ?_)⟩
      intro hc
      exact Fin.succAbove_ne u _ (hu _ _ ⟨_, hc⟩)

/-- The four template pairs form a matching in the five-edge link. -/
def matchingIntoResidual : Copy (matchingGraph 4) residualTarget :=
  copyOfPairs (auxLeft.symm.toEmbedding.trans (Fin.castLEEmb (by decide))) (by
    intro i
    fin_cases i <;> decide)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen
