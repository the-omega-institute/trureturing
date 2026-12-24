/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SevenVertices/Target35
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SevenVertices/Target35
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Both Ramsey thresholds of the six-edge star are eleven. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaRamseyBounds
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fin.Tuple.Embedding

/-! The common ordinary and target Ramsey threshold for Yoshida's six-edge star. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SevenVertices.Target35

open SimpleGraph YoshidaTargetRamsey YoshidaTargetCensus

private abbrev star (k : ℕ) : SimpleGraph (Fin (k + 1)) := starGraph (Fin.last k)

private theorem star_edge_count (k : ℕ) : (star k).edgeSet.ncard = k := by
  rw [← Set.fintypeCard_eq_ncard, card_edgeSet]
  simpa using (isTree_starGraph (r := Fin.last k)).card_edgeFinset

private theorem six_neighbors (R : SimpleGraph (Fin 11)) :
    ∃ v b, 6 ≤ ((colorGraph R b).neighborSet v).ncard := by
  classical
  by_contra! h
  have hdeg (v : Fin 11) : R.degree v = 5 := by
    have hr : R.degree v < 6 := by simpa only [colorGraph, ite_true, ncard_neighborSet] using h v true
    have hb : Rᶜ.degree v < 6 := by
      simpa only [colorGraph, Bool.false_eq_true, ite_false, ncard_neighborSet] using h v false
    rw [degree_compl] at hb
    simp only [Fintype.card_fin] at hb
    omega
  have hsum := R.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  omega

/-- With at most `6 - k` vertices forbidden, an available center has `k` leaves of one color. -/
private theorem available_leaves (R : SimpleGraph (Fin 11)) (S : Finset (Fin 11))
    {k : ℕ} (hbudget : S.card + k ≤ 6) :
    ∃ v ∉ S, ∃ (b : Bool) (L : Finset (Fin 11)), k ≤ L.card ∧
      ∀ w ∈ L, w ∉ S ∧ (colorGraph R b).Adj v w := by
  classical
  by_cases hk : k = 6
  · subst k
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨v, b, h⟩ := six_neighbors R
    refine ⟨v, by simp [hS], b, (colorGraph R b).neighborFinset v, ?_, ?_⟩
    · simpa only [card_neighborFinset_eq_degree, ncard_neighborSet] using h
    · exact fun w hw => ⟨by simp [hS], (mem_neighborFinset _ _ _).mp hw⟩
  · have hfresh : (Finset.univ \ S).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
        Fintype.card_fin]
      omega
    obtain ⟨v, hv⟩ := hfresh
    have hvS := (Finset.mem_sdiff.mp hv).2
    let pool : Finset (Fin 11) := Finset.univ \ insert v S
    have hpool : pool.card = 11 - (S.card + 1) := by
      dsimp only [pool]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_insert_of_notMem hvS]
    let red := pool.filter (R.Adj v)
    let blue := pool.filter (fun w => ¬ R.Adj v w)
    have hsplit : red.card + blue.card = pool.card :=
      Finset.card_filter_add_card_filter_not (s := pool) (R.Adj v)
    -- For k ≤ 5 the pool has at least k + 4 vertices, hence at least 2 * k - 1.
    by_cases hr : k ≤ red.card
    · refine ⟨v, hvS, true, red, hr, fun w hw => ?_⟩
      obtain ⟨hp, ha⟩ := Finset.mem_filter.mp hw
      exact ⟨fun hwS => (Finset.mem_sdiff.mp hp).2 (Finset.mem_insert_of_mem hwS), ha⟩
    · refine ⟨v, hvS, false, blue, by omega, fun w hw => ?_⟩
      obtain ⟨hp, ha⟩ := Finset.mem_filter.mp hw
      have hnot := (Finset.mem_sdiff.mp hp).2
      exact ⟨fun hwS => hnot (Finset.mem_insert_of_mem hwS),
        fun h => hnot (h ▸ Finset.mem_insert_self _ _), ha⟩

private theorem star_copy (R : SimpleGraph (Fin 11)) (S : Finset (Fin 11))
    {k : ℕ} (hbudget : S.card + k ≤ 6) :
    ∃ f : Copy (star k) (⊤ : SimpleGraph (Fin 11)),
      (∀ i, f i ∉ S) ∧ (∃ b, f.toSubgraph.spanningCoe ≤ colorGraph R b) := by
  classical
  obtain ⟨v, hv, b, L, hL, hleaf⟩ := available_leaves R S hbudget
  obtain ⟨g⟩ : Nonempty (Fin k ↪ (L : Set (Fin 11))) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hL)
  let leaves := g.trans (Function.Embedding.subtype _)
  have hne : v ∉ Set.range leaves := by
    rintro ⟨i, hi⟩
    exact (hleaf _ (g i).property).2.ne hi.symm
  let e := Fin.Embedding.snoc leaves hne
  let f : Copy (star k) (⊤ : SimpleGraph (Fin 11)) :=
    ⟨⟨e, fun h => (SimpleGraph.top_adj _ _).mpr (e.injective.ne h.ne)⟩, e.injective⟩
  have hlast : f (Fin.last k) = v := Fin.Embedding.snoc_last (ha := hne)
  have hcast (i : Fin k) : f i.castSucc = (g i).val :=
    Fin.Embedding.snoc_castSucc (ha := hne)
  have hcenter {i : Fin (k + 1)} (hi : i ≠ Fin.last k) :
      (colorGraph R b).Adj (f (Fin.last k)) (f i) := by
    refine Fin.lastCases (fun hi => (hi rfl).elim) (fun j _ => ?_) i hi
    rw [hlast, hcast]
    exact (hleaf _ (g j).property).2
  refine ⟨f, fun i => Fin.lastCases (by simpa only [hlast] using hv)
    (fun j => by rw [hcast]; exact (hleaf _ (g j).property).1) i, b, ?_⟩
  rintro _ _ ⟨i, j, hij, rfl, rfl⟩
  rcases (starGraph_adj.mp hij).2 with rfl | rfl
  · exact hcenter (Ne.symm hij.ne)
  · exact (hcenter hij.ne).symm

private theorem center_mem_star_edge {k : ℕ}
    (f : Copy (star k) (⊤ : SimpleGraph (Fin 11))) {e : Sym2 (Fin 11)}
    (he : e ∈ f.toSubgraph.edgeSet) : f (Fin.last k) ∈ e := by
  rw [Subgraph.edgeSet_map, Subgraph.edgeSet_top] at he
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := he
  rcases (starGraph_adj.mp hxy).2 with rfl | rfl
  · exact Sym2.mem_mk_left _ _
  · exact Sym2.mem_mk_right _ _

/-- Pack in decreasing size, excluding the center of each chosen star from all later links. -/
private theorem pack_stars (R : SimpleGraph (Fin 11)) (k : ℕ) (S : Finset (Fin 11))
    (hbudget : S.card + k ≤ 6) :
    ∃ f : (i : Fin k) → Copy (star (i.val + 1)) (⊤ : SimpleGraph (Fin 11)),
      (∀ i a, f i a ∉ S) ∧
      (∀ i, ∃ b, (f i).toSubgraph.spanningCoe ≤ colorGraph R b) ∧
      Pairwise (fun i j => Disjoint (f i).toSubgraph.edgeSet (f j).toSubgraph.edgeSet) := by
  induction k generalizing S with
  | zero =>
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun {i} => i.elim0⟩
  | succ k ih =>
    obtain ⟨last, hfresh, hlast⟩ := star_copy R S hbudget
    let v := last (Fin.last (k + 1))
    have hcard : (insert v S).card = S.card + 1 :=
      Finset.card_insert_of_notMem (hfresh (Fin.last (k + 1)))
    obtain ⟨rest, hrest, hmono, hdis⟩ := ih (insert v S) (by omega)
    let f : (i : Fin (k + 1)) → Copy (star (i.val + 1)) (⊤ : SimpleGraph (Fin 11)) :=
      Fin.snoc rest last
    have hcross (j : Fin k) :
        Disjoint last.toSubgraph.edgeSet (rest j).toSubgraph.edgeSet := by
      refine Set.disjoint_left.mpr (fun e hlastEdge hrestEdge => ?_)
      have hmem := Subgraph.mem_verts_of_mem_edge hrestEdge (center_mem_star_edge last hlastEdge)
      obtain ⟨a, _, ha⟩ := hmem
      exact hrest j a (ha ▸ Finset.mem_insert_self v S)
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j a ha => ?_) i
      · intro a
        simpa only [f, Fin.snoc_last] using hfresh a
      · exact hrest j a (Finset.mem_insert_of_mem (by simpa only [f, Fin.snoc_castSucc] using ha))
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [f, Fin.snoc_last] using hlast
      · simpa only [f, Fin.snoc_castSucc] using hmono j
    · intro i j
      refine Fin.lastCases ?_ (fun a => ?_) i
      · refine Fin.lastCases (fun h => (h rfl).elim) (fun b _ => ?_) j
        simpa only [f, Fin.snoc_last, Fin.snoc_castSucc] using hcross b
      · refine Fin.lastCases (fun _ => ?_) (fun b h => ?_) j
        · simpa only [f, Fin.snoc_castSucc, Fin.snoc_last] using (hcross a).symm
        · simpa only [f, Fin.snoc_castSucc] using hdis (fun hEq => h (congrArg Fin.castSucc hEq))

private def star_inclusion {k m : ℕ} (h : k ≤ m) : Copy (star k) (star m) := by
  let leaves := (Fin.castLEEmb h).trans Fin.castSuccEmb
  have hne : Fin.last m ∉ Set.range leaves := by
    rintro ⟨i, hi⟩
    exact Fin.castSucc_ne_last _ hi
  let e := Fin.Embedding.snoc leaves hne
  refine ⟨⟨e, fun {i j} hij => ?_⟩, e.injective⟩
  refine starGraph_adj.mpr ⟨e.injective.ne hij.ne, ?_⟩
  rcases (starGraph_adj.mp hij).2 with rfl | rfl
  · exact Or.inl Fin.Embedding.snoc_last
  · exact Or.inr Fin.Embedding.snoc_last

private theorem target_upper : TargetForces (star 6) 11 := by
  intro R
  obtain ⟨f, _, hmono, hdis⟩ := pack_stars R 6 ∅ (by simp)
  refine ⟨5, fun i => (f i).toSubgraph, (star_edge_count 6).symm,
    fun i => (copy_edgeCount (f i)).trans (star_edge_count _), hmono, hdis, ?_,
    ⟨(f (Fin.last 5)).isoToSubgraph.symm⟩⟩
  intro i j hij
  exact ⟨(f j).isoToSubgraph.toCopy.comp
    ((star_inclusion (by omega)).comp (f i).isoToSubgraph.symm.toCopy)⟩

private theorem ordinary_lower {n : ℕ} (hn : n ≤ 10) : ¬ OrdinaryForces (star 6) n := by
  classical
  -- Red consists of two five-vertex cliques. Blue consists of the edges across the cut.
  let split : SimpleGraph (Fin 10) :=
    { Adj x y := x ≠ y ∧ (x.val < 5 ↔ y.val < 5)
      symm := ⟨fun {_ _} h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let R := split.comap (Fin.castLEEmb hn)
  have degree_bound (b : Bool) (v : Fin n) : (colorGraph R b).degree v ≤ 5 := by
    have half_of_neighbor (u : (colorGraph R b).neighborSet v) :
        (u.val.val < 5) ↔ ((v.val < 5) ↔ b = true) := by
      obtain ⟨u, hu⟩ := u
      cases b
      · change v ≠ u ∧ ¬ (_ ∧ (v.val < 5 ↔ u.val < 5)) at hu
        have hne : Fin.castLEEmb hn v ≠ Fin.castLEEmb hn u :=
          (Fin.castLEEmb hn).injective.ne hu.1
        simp only [Bool.false_eq_true, iff_false]
        tauto
      · change _ ∧ (v.val < 5 ↔ u.val < 5) at hu
        simpa using hu.2.symm
    -- All neighbors of a fixed color lie on one side of the cut.
    let residue : (colorGraph R b).neighborSet v → Fin 5 :=
      fun u => ⟨u.val.val % 5, Nat.mod_lt _ (by decide)⟩
    have hi : Function.Injective residue := by
      intro x y h
      have hmod : x.val.val % 5 = y.val.val % 5 := congrArg Fin.val h
      have hx := x.val.isLt
      have hy := y.val.isLt
      have hhalf := (half_of_neighbor x).trans (half_of_neighbor y).symm
      apply Subtype.ext
      apply Fin.ext
      omega
    simpa only [card_neighborSet_eq_degree, Fintype.card_fin] using
      Fintype.card_le_of_injective residue hi
  intro hforces
  obtain ⟨b, ⟨f⟩⟩ := hforces R
  have h := (f.degree_le (Fin.last 6)).trans (degree_bound b _)
  change (starGraph (Fin.last 6)).degree (Fin.last 6) ≤ 5 at h
  rw [degree_starGraph_center, Fintype.card_fin] at h
  omega

/-- The census label decodes to the six-edge star centered at its last vertex. -/
private theorem graph6_sixStar : graph6Graph "F??Fw" = starGraph (Fin.last 6) := by
  -- Compare the decoded and star adjacencies on all ordered pairs in the kernel.
  have h : ∀ x y : Fin 7, (graph6Graph "F??Fw").Adj x y ↔ (starGraph (Fin.last 6)).Adj x y := by
    let pairDec (x y : Fin 7) :
        Decidable ((graph6Graph "F??Fw").Adj x y ↔ (starGraph (Fin.last 6)).Adj x y) :=
      @instDecidableIff _ _ (inferInstanceAs (Decidable (_ = true))) inferInstance
    let rowDec (x : Fin 7) := @Fintype.decidableForallFintype _ _ (pairDec x) inferInstance
    exact @of_decide_eq_true _ (@Fintype.decidableForallFintype _ _ rowDec inferInstance) rfl
  ext x y
  exact h x y

/-- Eleven is the least positive host order forcing the labeled six-edge star in either
the ordinary or the target Ramsey sense. -/
theorem exact :
    IsLeast {n | 0 < n ∧ OrdinaryForces (graph6Graph "F??Fw") n} 11 ∧
    IsLeast {n | 0 < n ∧ TargetForces (graph6Graph "F??Fw") n} 11 := by
  rw [graph6_sixStar]
  exact YoshidaRamseyBounds.exact_of_bounds (by decide) target_upper
    (fun n hn => ordinary_lower (by omega))

set_option linter.style.longLine.maxLineLength 103

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SevenVertices.Target35
