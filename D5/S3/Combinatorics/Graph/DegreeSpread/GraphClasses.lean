/- GID: D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/DegreeSpread/GraphClasses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Construction orders for maximal degeneracy and d-trees. -/

import D5.S3.Combinatorics.Graph.DeletionResilientCliques.ColorableInducedSubgraph
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators

/-! # The graph classes in Caro–Zarb's Problem 35

The construction order in [Caro–Zarb, Lemma 5](https://arxiv.org/html/2612.16300v1#Thmtheorem5)
is indexed here from zero. The induced-subgraph formulation of degeneracy suffices because
deleting edges on a fixed vertex set can only lower degrees.
-/

set_option autoImplicit false

open scoped BigOperators Classical

namespace CaroZarb

noncomputable section

variable {n d : ℕ}

/-- Every nonempty induced subgraph has a vertex of degree at most `d`. -/
def IsDegenerate (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty →
    ∃ v : (s : Set (Fin n)), (G.induce (s : Set (Fin n))).degree v ≤ d

/-- Edge maximality among the `d`-degenerate graphs on the same vertex set. -/
def IsMaximalDegenerate (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  IsDegenerate G d ∧ ∀ H : SimpleGraph (Fin n), G < H → ¬ IsDegenerate H d

/-- The neighbors of `order i` already present when that vertex is inserted. -/
def backNeighbors (G : SimpleGraph (Fin n)) (order : Fin n ≃ Fin n) (i : Fin n) :
    Finset (Fin n) :=
  ColorableInducedSubgraph.earlierNeighbors G (fun v => (order.symm v).val) (order i)

@[simp] theorem mem_backNeighbors {G : SimpleGraph (Fin n)} {order : Fin n ≃ Fin n}
    {i v : Fin n} : v ∈ backNeighbors G order i ↔ G.Adj (order i) v ∧ order.symm v < i := by
  simp only [backNeighbors, ColorableInducedSubgraph.earlierNeighbors, Finset.mem_filter,
    SimpleGraph.mem_neighborFinset, Equiv.symm_apply_apply, Fin.lt_def]

/-- A construction order with as many earlier neighbors as degeneracy permits at each step. -/
def IsSaturatedOrder (G : SimpleGraph (Fin n)) (d : ℕ) (order : Fin n ≃ Fin n) : Prop :=
  ∀ i, (backNeighbors G order i).card = min d i.val

private theorem degree_induce_eq_card_filter (G : SimpleGraph (Fin n)) (s : Finset (Fin n))
    (v : (s : Set (Fin n))) :
    (G.induce (s : Set (Fin n))).degree v = (s.filter (G.Adj v.val)).card := by
  have hcard := congrArg Finset.card
    (SimpleGraph.map_neighborFinset_induce (G := G) (s := (s : Set (Fin n))) v)
  rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, Finset.toFinset_coe] at hcard
  have hfilter : G.neighborFinset v.val ∩ s = s.filter (G.Adj v.val) := by
    ext w
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    exact and_comm
  rw [← SimpleGraph.ncard_neighborSet] at hcard
  rw [← SimpleGraph.ncard_neighborSet]
  exact hcard.trans (congrArg Finset.card hfilter)

private theorem exists_rank (G : SimpleGraph (Fin n)) (hG : IsDegenerate G d)
    (s : Finset (Fin n)) :
    ∃ rank : Fin n → ℕ,
      Set.InjOn rank (s : Set (Fin n)) ∧
      (∀ u ∈ s, rank u < s.card) ∧
      ∀ u ∈ s, (s.filter fun w => G.Adj u w ∧ rank w < rank u).card ≤ d := by
  refine Finset.strongInductionOn s ?_
  intro s ih
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  obtain ⟨v, hvDegree⟩ := hG s hs
  have hv : v.val ∈ s := v.property
  rw [degree_induce_eq_card_filter] at hvDegree
  let t := s.erase v.val
  obtain ⟨rank, hInj, hRank, hBack⟩ := ih t (Finset.erase_ssubset hv)
  let nextRank := fun u : Fin n => if u = v.val then t.card else rank u
  have hvRank : nextRank v.val = t.card := ite_eq_left rfl
  have hlt : t.card < s.card := Finset.card_erase_lt_of_mem hv
  have hMem {u : Fin n} (hu : u ∈ s) (hne : u ≠ v.val) : u ∈ t :=
    Finset.mem_erase.mpr ⟨hne, hu⟩
  have hOld {u : Fin n} (hne : u ≠ v.val) : nextRank u = rank u := ite_eq_right hne
  have hBelow {u : Fin n} (hu : u ∈ s) (hne : u ≠ v.val) : nextRank u < t.card := by
    rw [hOld hne]
    exact hRank u (hMem hu hne)
  refine ⟨nextRank, ?_, ?_, ?_⟩
  · intro u hu w hw heq
    by_cases huv : u = v.val
    · subst u
      by_contra hne
      exact (hBelow hw (Ne.symm hne)).ne (heq.symm.trans hvRank)
    · by_cases hwv : w = v.val
      · subst w
        exact ((hBelow hu huv).ne (heq.trans hvRank)).elim
      · exact hInj (hMem hu huv) (hMem hw hwv) ((hOld huv).symm.trans (heq.trans (hOld hwv)))
  · intro u hu
    by_cases huv : u = v.val
    · simpa only [huv, hvRank] using hlt
    · exact (hBelow hu huv).trans hlt
  · intro u hu
    by_cases huv : u = v.val
    · subst u
      exact (Finset.card_le_card fun _ hw => by
        obtain ⟨hwS, hwAdj, _⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨hwS, hwAdj⟩).trans hvDegree
    · apply le_trans (Finset.card_le_card ?_) (hBack u (hMem hu huv))
      intro w hw
      obtain ⟨hwS, hwAdj, hwLt⟩ := Finset.mem_filter.mp hw
      have hwv : w ≠ v.val := by
        rintro rfl
        exact (not_lt_of_ge (hBelow hu huv).le) (hvRank ▸ hwLt)
      rw [hOld hwv, hOld huv] at hwLt
      exact Finset.mem_filter.mpr ⟨hMem hwS hwv, hwAdj, hwLt⟩

/-- Backward elimination on nonempty induced subgraphs constructs a degeneracy order. -/
private theorem IsDegenerate.exists_order {G : SimpleGraph (Fin n)} (hG : IsDegenerate G d) :
    ∃ order : Fin n ≃ Fin n, ∀ i, (backNeighbors G order i).card ≤ d := by
  obtain ⟨rank, hInj, hRank, hBack⟩ := exists_rank G hG Finset.univ
  let position : Fin n → Fin n := fun v =>
    ⟨rank v, by simpa only [Finset.card_univ, Fintype.card_fin] using hRank v (Finset.mem_univ v)⟩
  have hPosition : Function.Injective position := fun _ _ heq =>
    hInj (Finset.mem_univ _) (Finset.mem_univ _) (congrArg Fin.val heq)
  let order := (Equiv.ofBijective position
    ⟨hPosition, Finite.surjective_of_injective hPosition⟩).symm
  have hRankOrder (v : Fin n) : (order.symm v).val = rank v := rfl
  refine ⟨order, fun i => ?_⟩
  have hRow : backNeighbors G order i =
      Finset.univ.filter (fun w => G.Adj (order i) w ∧ rank w < rank (order i)) := by
    ext w
    simp only [mem_backNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    have hi : rank (order i) = i.val := (hRankOrder (order i)).symm.trans
      (congrArg Fin.val (order.symm_apply_apply i))
    change (G.Adj (order i) w ∧ (order.symm w).val < i.val) ↔ _
    rw [hRankOrder, hi]
  rw [hRow]
  exact hBack (order i) (Finset.mem_univ _)

/-- The last vertex of any nonempty induced subgraph has only earlier neighbors in it. -/
private theorem isDegenerate_of_order {G : SimpleGraph (Fin n)} {order : Fin n ≃ Fin n}
    (hOrder : ∀ i, (backNeighbors G order i).card ≤ d) : IsDegenerate G d := by
  intro s hs
  let rank := fun v : Fin n => (order.symm v).val
  obtain ⟨v, hv, hMax⟩ := s.exists_mem_eq_sup hs rank
  refine ⟨⟨v, hv⟩, ?_⟩
  rw [degree_induce_eq_card_filter]
  apply le_trans (Finset.card_le_card ?_) (hOrder (order.symm v))
  intro w hw
  obtain ⟨hwS, hwAdj⟩ := Finset.mem_filter.mp hw
  have hle : rank w ≤ rank v := hMax ▸ Finset.le_sup (f := rank) hwS
  have hne : rank w ≠ rank v := fun heq =>
    hwAdj.ne (order.symm.injective (Fin.ext heq)).symm
  refine mem_backNeighbors.mpr ⟨?_, ?_⟩
  · rwa [order.apply_symm_apply]
  · change rank w < rank v
    exact lt_of_le_of_ne hle hne

private theorem isDegenerate_iff_exists_order {G : SimpleGraph (Fin n)} :
    IsDegenerate G d ↔ ∃ order : Fin n ≃ Fin n, ∀ i, (backNeighbors G order i).card ≤ d :=
  ⟨IsDegenerate.exists_order, fun ⟨_, hOrder⟩ => isDegenerate_of_order hOrder⟩

/-- The vertices present strictly before index `i`. -/
def earlierVertices (order : Fin n ≃ Fin n) (i : Fin n) : Finset (Fin n) :=
  (Finset.Iio i).map order.toEmbedding

@[simp] theorem mem_earlierVertices {order : Fin n ≃ Fin n} {i v : Fin n} :
    v ∈ earlierVertices order i ↔ order.symm v < i := by
  rw [earlierVertices, Finset.mem_map_equiv, Finset.mem_Iio]

@[simp] theorem card_earlierVertices (order : Fin n ≃ Fin n) (i : Fin n) :
    (earlierVertices order i).card = i.val := by
  rw [earlierVertices, Finset.card_map, Fin.card_Iio]

private theorem backNeighbors_subset_earlierVertices (G : SimpleGraph (Fin n))
    (order : Fin n ≃ Fin n) (i : Fin n) :
    backNeighbors G order i ⊆ earlierVertices order i :=
  fun _ hv => mem_earlierVertices.mpr (mem_backNeighbors.mp hv).2

private theorem card_backNeighbors_le_min {G : SimpleGraph (Fin n)} {order : Fin n ≃ Fin n}
    (hOrder : ∀ i, (backNeighbors G order i).card ≤ d) (i : Fin n) :
    (backNeighbors G order i).card ≤ min d i.val := by
  refine le_min (hOrder i) ?_
  rw [← card_earlierVertices order i]
  exact Finset.card_le_card (backNeighbors_subset_earlierVertices G order i)

/-- Adding an edge to an earlier nonneighbor changes only the row of its later endpoint. -/
private theorem backNeighbors_sup_edge (G : SimpleGraph (Fin n)) (order : Fin n ≃ Fin n)
    {i w : Fin n} (hw : order.symm w < i) (j : Fin n) :
    backNeighbors (G ⊔ SimpleGraph.edge (order i) w) order j =
      if j = i then insert w (backNeighbors G order j) else backNeighbors G order j := by
  have orient {u : Fin n} (hu : order.symm u < j)
      (hEdge : (SimpleGraph.edge (order i) w).Adj (order j) u) : j = i ∧ u = w := by
    rcases ((SimpleGraph.edge_adj ..).mp hEdge).1 with ⟨hji, huw⟩ | ⟨hjw, hui⟩
    · exact ⟨order.injective hji, huw⟩
    · have hj : j = order.symm w := by rw [← hjw, Equiv.symm_apply_apply]
      have hiw : i < order.symm w := by simpa only [hui, Equiv.symm_apply_apply, hj] using hu
      exact ((not_lt_of_ge hw.le) hiw).elim
  have hne : order i ≠ w := fun heq => hw.ne (by rw [← heq, Equiv.symm_apply_apply])
  have hEdge : (SimpleGraph.edge (order i) w).Adj (order i) w :=
    (SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
  ext u
  rw [mem_backNeighbors, SimpleGraph.sup_adj]
  by_cases hji : j = i
  · subst j
    rw [ite_eq_left rfl, Finset.mem_insert, mem_backNeighbors]
    constructor
    · rintro ⟨hadj | he, hu⟩
      · exact Or.inr ⟨hadj, hu⟩
      · exact Or.inl (orient hu he).2
    · rintro (rfl | ⟨hadj, hu⟩)
      · exact ⟨Or.inr hEdge, hw⟩
      · exact ⟨Or.inl hadj, hu⟩
  · rw [ite_eq_right hji, mem_backNeighbors]
    constructor
    · rintro ⟨hadj | he, hu⟩
      · exact ⟨hadj, hu⟩
      · exact (hji (orient hu he).1).elim
    · exact fun ⟨hadj, hu⟩ => ⟨Or.inl hadj, hu⟩

/-- Every degeneracy order of an edge-maximal graph is saturated. -/
private theorem IsMaximalDegenerate.saturated_order {G : SimpleGraph (Fin n)} {order : Fin n ≃ Fin n}
    (hG : IsMaximalDegenerate G d) (hOrder : ∀ i, (backNeighbors G order i).card ≤ d) :
    IsSaturatedOrder G d order := by
  intro i
  apply le_antisymm (card_backNeighbors_le_min hOrder i)
  by_contra! hsmall
  have hEarlier : (backNeighbors G order i).card < (earlierVertices order i).card := by
    rw [card_earlierVertices]
    exact hsmall.trans_le (min_le_right _ _)
  obtain ⟨w, hw, hwNew⟩ := Finset.exists_mem_notMem_of_card_lt_card hEarlier
  have hwLt := mem_earlierVertices.mp hw
  have hMissing : ¬ G.Adj (order i) w := fun hadj => hwNew (mem_backNeighbors.mpr ⟨hadj, hwLt⟩)
  have hne : order i ≠ w := fun heq => hwLt.ne (by rw [← heq, Equiv.symm_apply_apply])
  refine hG.2 _ (G.lt_sup_edge _ _ hne hMissing) (isDegenerate_of_order (order := order) ?_)
  intro j
  rw [backNeighbors_sup_edge G order hwLt j]
  by_cases hji : j = i
  · subst j
    rw [ite_eq_left rfl, Finset.card_insert_of_notMem hwNew]
    exact hsmall.trans_le (min_le_left _ _)
  · rw [ite_eq_right hji]
    exact hOrder j

/-- Each edge appears once, in the row of its later endpoint. -/
private theorem card_edges_eq_sum_backNeighbors (G : SimpleGraph (Fin n)) (order : Fin n ≃ Fin n) :
    G.edgeFinset.card = ∑ i, (backNeighbors G order i).card := by
  let rows := (Finset.univ : Finset (Fin n)).sigma (backNeighbors G order)
  have hCount : rows.card = G.edgeFinset.card := by
    refine Finset.card_bij (fun a _ => s(order a.1, a.2)) ?_ ?_ ?_
    · intro a ha
      exact SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr
        (mem_backNeighbors.mp (Finset.mem_sigma.mp ha).2).1)
    · rintro ⟨i, v⟩ hi ⟨j, w⟩ hj heq
      change s(order i, v) = s(order j, w) at heq
      have hv : order.symm v < i := (mem_backNeighbors.mp (Finset.mem_sigma.mp hi).2).2
      have hw : order.symm w < j := (mem_backNeighbors.mp (Finset.mem_sigma.mp hj).2).2
      rcases Sym2.eq_iff.mp heq with ⟨hij, hvw⟩ | ⟨hiw, hvj⟩
      · have hij' : i = j := order.injective hij
        subst j
        subst w
        rfl
      · rw [hvj, order.symm_apply_apply] at hv
        rw [← hiw, order.symm_apply_apply] at hw
        exact (lt_asymm hv hw).elim
    · intro e
      refine Sym2.inductionOn e ?_
      intro v w he
      have hadj := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      have hne : order.symm w ≠ order.symm v := fun h => hadj.ne (order.symm.injective h).symm
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · refine ⟨⟨order.symm v, w⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · exact mem_backNeighbors.mpr ⟨by simpa only [order.apply_symm_apply] using hadj, hlt⟩
        · change s(order (order.symm v), w) = s(v, w)
          rw [order.apply_symm_apply]
      · refine ⟨⟨order.symm w, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · exact mem_backNeighbors.mpr ⟨by simpa only [order.apply_symm_apply] using hadj.symm, hlt⟩
        · change s(order (order.symm w), v) = s(v, w)
          rw [order.apply_symm_apply, Sym2.eq_swap]
  simpa only [rows, Finset.card_sigma] using hCount.symm

/-- The universal edge bound, expressed by the capacity of each row. -/
private theorem IsDegenerate.card_edges_le {G : SimpleGraph (Fin n)} (hG : IsDegenerate G d) :
    G.edgeFinset.card ≤ ∑ i : Fin n, min d i.val := by
  obtain ⟨order, hOrder⟩ := hG.exists_order
  rw [card_edges_eq_sum_backNeighbors G order]
  exact Finset.sum_le_sum fun i _ => card_backNeighbors_le_min hOrder i

private theorem IsSaturatedOrder.card_edges {G : SimpleGraph (Fin n)} {order : Fin n ≃ Fin n}
    (hOrder : IsSaturatedOrder G d order) : G.edgeFinset.card = ∑ i : Fin n, min d i.val := by
  rw [card_edges_eq_sum_backNeighbors G order]
  exact Finset.sum_congr rfl fun i _ => hOrder i

/-- The saturated order attains the edge bound, so any added edge destroys degeneracy. -/
private theorem IsSaturatedOrder.isMaximalDegenerate {G : SimpleGraph (Fin n)} {order : Fin n ≃ Fin n}
    (hOrder : IsSaturatedOrder G d order) : IsMaximalDegenerate G d := by
  refine ⟨isDegenerate_of_order (order := order) (fun i => (hOrder i).le.trans (min_le_left _ _)), ?_⟩
  intro H hGH hH
  have hlt := Finset.card_lt_card (SimpleGraph.edgeFinset_strict_mono hGH)
  exact (not_lt_of_ge (hH.card_edges_le.trans_eq hOrder.card_edges.symm)) hlt

theorem isMaximalDegenerate_iff_exists_saturatedOrder {G : SimpleGraph (Fin n)} :
    IsMaximalDegenerate G d ↔ ∃ order : Fin n ≃ Fin n, IsSaturatedOrder G d order := by
  constructor
  · intro hG
    obtain ⟨order, hOrder⟩ := hG.1.exists_order
    exact ⟨order, hG.saturated_order hOrder⟩
  · rintro ⟨order, hOrder⟩
    exact hOrder.isMaximalDegenerate

theorem IsSaturatedOrder.backNeighbors_eq_earlierVertices {G : SimpleGraph (Fin n)}
    {order : Fin n ≃ Fin n} (hOrder : IsSaturatedOrder G d order) {i : Fin n} (hi : i.val ≤ d) :
    backNeighbors G order i = earlierVertices order i := by
  apply Finset.eq_of_subset_of_card_le (backNeighbors_subset_earlierVertices G order i)
  rw [hOrder i, card_earlierVertices, min_eq_right hi]

/-- The prefix through index `i`, including the vertex at index `i`. -/
private def prefixVertices (order : Fin n ≃ Fin n) (i : Fin n) : Finset (Fin n) :=
  (Finset.Iic i).map order.toEmbedding

@[simp] private theorem mem_prefix {order : Fin n ≃ Fin n} {i v : Fin n} :
    v ∈ prefixVertices order i ↔ order.symm v ≤ i := by
  rw [prefixVertices, Finset.mem_map_equiv, Finset.mem_Iic]

@[simp] private theorem card_prefix (order : Fin n ≃ Fin n) (i : Fin n) :
    (prefixVertices order i).card = i.val + 1 := by
  rw [prefixVertices, Finset.card_map, Fin.card_Iic]

/-- In a saturated order, every prefix of size at most `d + 1` induces a clique. -/
private theorem IsSaturatedOrder.prefix_isClique {G : SimpleGraph (Fin n)} {order : Fin n ≃ Fin n}
    (hOrder : IsSaturatedOrder G d order) {i : Fin n} (hi : i.val ≤ d) :
    G.IsClique (prefixVertices order i : Set (Fin n)) := by
  have adj_of_lt {u v : Fin n} (hv : v ∈ prefixVertices order i)
      (hlt : order.symm u < order.symm v) : G.Adj u v := by
    have hvIndex : (order.symm v).val ≤ i.val := mem_prefix.mp hv
    have hvPos : (order.symm v).val ≤ d := hvIndex.trans hi
    have hu : u ∈ backNeighbors G order (order.symm v) := by
      rw [hOrder.backNeighbors_eq_earlierVertices (i := order.symm v) hvPos]
      exact mem_earlierVertices.mpr hlt
    simpa only [order.apply_symm_apply] using (mem_backNeighbors.mp hu).1.symm
  intro u hu v hv hne
  rcases lt_or_gt_of_ne (fun h => hne (order.symm.injective h)) with hlt | hlt
  · exact adj_of_lt hv hlt
  · exact (adj_of_lt hu hlt).symm

/-- A `d`-tree starts with `K_d` and each subsequent vertex joins an earlier `d`-clique. -/
def IsDTree (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  d ≤ n ∧ ∃ order : Fin n ≃ Fin n, IsSaturatedOrder G d order ∧
    ∀ i, d ≤ i.val → G.IsClique (backNeighbors G order i : Set (Fin n))

theorem IsDTree.isMaximalDegenerate {G : SimpleGraph (Fin n)} (hG : IsDTree G d) :
    IsMaximalDegenerate G d := by
  obtain ⟨_, order, hOrder, _⟩ := hG
  exact hOrder.isMaximalDegenerate

/-- A saturated order on at least `d + 1` vertices gives a degree lower bound at every vertex. -/
theorem IsSaturatedOrder.degree_ge {G : SimpleGraph (Fin n)} {order : Fin n ≃ Fin n}
    (hOrder : IsSaturatedOrder G d order) (hn : d < n) (v : Fin n) : d ≤ G.degree v := by
  by_cases hv : d ≤ (order.symm v).val
  · have hRow : (backNeighbors G order (order.symm v)).card = d :=
      (hOrder _).trans (min_eq_left hv)
    rw [← hRow, ← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro w hw
    simpa only [SimpleGraph.mem_neighborFinset, order.apply_symm_apply] using
      (mem_backNeighbors.mp hw).1
  · let i : Fin n := ⟨d, hn⟩
    have hvPrefix : v ∈ prefixVertices order i := by
      apply mem_prefix.mpr
      change (order.symm v).val ≤ d
      exact (lt_of_not_ge hv).le
    have hClique := hOrder.prefix_isClique (i := i) (show i.val ≤ d from le_rfl)
    have hCount : ((prefixVertices order i).erase v).card = d := by
      simpa only [Finset.card_erase_of_mem hvPrefix, card_prefix, Nat.add_sub_cancel_right] using
        (show i.val = d from rfl)
    rw [← hCount, ← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro w hw
    obtain ⟨hwNe, hwPrefix⟩ := Finset.mem_erase.mp hw
    exact (G.mem_neighborFinset v w).mpr (hClique hvPrefix hwPrefix (Ne.symm hwNe))

/-- The final vertex in a saturated order has degree exactly `d` when `d < n`. -/
theorem IsSaturatedOrder.degree_last {G : SimpleGraph (Fin n)} {order : Fin n ≃ Fin n}
    (hOrder : IsSaturatedOrder G d order) (hn : d < n) :
    G.degree (order ⟨n - 1, by omega⟩) = d := by
  let i : Fin n := ⟨n - 1, by omega⟩
  have hi : d ≤ i.val := by dsimp [i]; omega
  have hRow : backNeighbors G order i = G.neighborFinset (order i) := by
    ext w
    rw [mem_backNeighbors, SimpleGraph.mem_neighborFinset]
    refine ⟨And.left, fun hw => ⟨hw, lt_of_le_of_ne ?_ ?_⟩⟩
    · change (order.symm w).val ≤ n - 1
      have hwLt := (order.symm w).isLt
      omega
    · intro heq
      have heq' := congrArg order heq
      rw [order.apply_symm_apply] at heq'
      exact hw.ne heq'.symm
  change G.degree (order i) = d
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hRow, hOrder i, min_eq_left hi]

private theorem twice_sum_row_capacity (d L : ℕ) :
    2 * (∑ i : Fin (d + L), min d i.val) = d * (d - 1) + 2 * (L * d) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => min d j), Finset.sum_range_add]
  have hInitial : (∑ j ∈ Finset.range d, min d j) = ∑ j ∈ Finset.range d, j := by
    exact Finset.sum_congr rfl fun j hj => min_eq_right (Finset.mem_range.mp hj).le
  have hRemaining : (∑ j ∈ Finset.range L, min d (d + j)) = L * d := by
    calc
      _ = ∑ _j ∈ Finset.range L, d := Finset.sum_congr rfl fun j _ => min_eq_left (by omega)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
  rw [hInitial, hRemaining, Nat.mul_add, Nat.mul_comm 2 (∑ j ∈ Finset.range d, j),
    Finset.sum_range_id_mul_two]

/-- The degree sum on the paper's range `n ≥ d + 1`. -/
private theorem IsSaturatedOrder.sum_degrees {G : SimpleGraph (Fin n)} {order : Fin n ≃ Fin n}
    (hOrder : IsSaturatedOrder G d order) (hn : d < n) :
    (∑ v, G.degree v) = n * d + d * (n - d - 1) := by
  rw [G.sum_degrees_eq_twice_card_edges, hOrder.card_edges]
  let L := n - d
  have hn' : n = d + L := by dsimp [L]; omega
  have hL : L - 1 + 1 = L := by dsimp [L]; omega
  have hInitial : d * (d - 1) + d = d * d := by
    by_cases hd : d = 0
    · simp [hd]
    calc
      _ = d * ((d - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = _ := congrArg (d * ·) (by omega)
  have hRemaining : d * (L - 1) + d = L * d := by
    calc
      _ = d * ((L - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = _ := by rw [hL, Nat.mul_comm]
  have hSum : 2 * (∑ i : Fin n, min d i.val) = d * (d - 1) + 2 * (L * d) := by
    rw [hn']
    exact twice_sum_row_capacity d L
  rw [hSum, show n - d - 1 = L - 1 from rfl, hn', Nat.add_mul d L d]
  omega

/-- The total degree in excess of `d`, used in the packed degree bound. -/
theorem IsMaximalDegenerate.sum_degree_excess {G : SimpleGraph (Fin n)}
    (hG : IsMaximalDegenerate G d) :
    (∑ v, (G.degree v - d)) = d * (n - d - 1) := by
  by_cases hn : d < n
  · obtain ⟨_, hOrder⟩ := isMaximalDegenerate_iff_exists_saturatedOrder.mp hG
    have hDeg := hOrder.sum_degrees hn
    rw [Finset.sum_tsub_distrib _ (fun v _ => hOrder.degree_ge hn v), hDeg]
    simp
  · have hnd : n ≤ d := le_of_not_gt hn
    have hzero (v : Fin n) : G.degree v - d = 0 := by
      have hv : G.degree v < n := by
        simpa only [Fintype.card_fin] using G.degree_lt_card_verts v
      exact Nat.sub_eq_zero_of_le (hv.le.trans hnd)
    simp [hzero, Nat.sub_eq_zero_of_le hnd]

end

end CaroZarb
