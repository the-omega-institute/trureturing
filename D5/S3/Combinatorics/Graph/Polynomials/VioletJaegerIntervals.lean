/- GID: D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Violet Jaeger activity intervals and the two-variable hypertree Tutte polynomial. -/

module

public import D5.S3.Combinatorics.Graph.Polynomials.ExchangeActivityIntervals
public import D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerActivities
public import D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerTour
public import D5.S3.Combinatorics.Graph.Polynomials.TothmereszActivitySeries
import Mathlib.Tactic

/-! # Nearest points and activity intervals for violet Jaeger trees -/

namespace D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerIntervals

open D5.S3.Combinatorics.Matroids.Polymatroids.PartitionCountExchange (transfer)

section Incidence

open SimpleGraph
open D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerActivities
open D5.S3.Combinatorics.Matroids.Polymatroids.PartitionCountExchange

variable {E W : Type*}

public abbrev SpanningTree (I : Set (E × W)) (B : Finset (Sym2 (E ⊕ W))) : Prop :=
  (B : Set (Sym2 (E ⊕ W))) ⊆ (incidenceGraph I).edgeSet ∧
    (fromEdgeSet (B : Set (Sym2 (E ⊕ W)))).IsTree

@[expose] public noncomputable def hypertreeVector (B : Finset (Sym2 (E ⊕ W))) (e : E) : ℤ :=
  emeraldDegree B e - 1

@[expose] public def hypertrees (I : Set (E × W)) : Set (E → ℤ) :=
  {x | ∃ B, SpanningTree I B ∧ hypertreeVector B = x}

private theorem hypertreeVector_transfer [DecidableEq E]
    {B C : Finset (Sym2 (E ⊕ W))} {i j : E}
    (h : emeraldDegree C = transfer (emeraldDegree B) i j) :
    hypertreeVector C = transfer (hypertreeVector B) i j := by
  funext e
  simp only [hypertreeVector, h, transfer]
  omega

private theorem hypertrees_symmetricExchange [Fintype E] [Finite W] [DecidableEq E]
    {I : Set (E × W)} (hc : (incidenceGraph I).Connected) (fallback : E) :
    SymmetricExchange (hypertrees I) := by
  let M := graphicMatroid (incidenceGraph I) hc
  let p := emeraldLabel (W := W) fallback
  have hbase {B} (hB : SpanningTree I B) :
      IsIntegralBase (partitionRank M p) (emeraldDegree B) := by
    rw [← groupedCount_eq_emeraldDegree fallback hB.1]
    exact groupedCount_isIntegralBase M p B ((graphicMatroid_isBase hc B).2 hB)
  have realize {z} (hz : IsIntegralBase (partitionRank M p) z) :
      ∃ B, SpanningTree I B ∧ emeraldDegree B = z := by
    obtain ⟨B, hB, hcount⟩ := exists_base_groupedCount M p hz
    have hs := (graphicMatroid_isBase hc B).1 hB
    rw [groupedCount_eq_emeraldDegree fallback hs.1] at hcount
    exact ⟨B, hs, hcount⟩
  rintro x y ⟨B, hB, rfl⟩ ⟨C, hC, rfl⟩ i hi
  have hi' : emeraldDegree C i < emeraldDegree B i := by
    simpa [hypertreeVector] using hi
  obtain ⟨j, hj, hB', hC'⟩ := symmetric_exchange (partitionRank_isRank M p)
    (hbase hB) (hbase hC) hi'
  obtain ⟨B', hB't, hB'd⟩ := realize hB'
  obtain ⟨C', hC't, hC'd⟩ := realize hC'
  exact ⟨j, by simpa [hypertreeVector] using hj,
    ⟨B', hB't, hypertreeVector_transfer hB'd⟩,
    ⟨C', hC't, hypertreeVector_transfer hC'd⟩⟩

/-- The fixed-order hypertree intervals partition the integer lattice of emerald coordinates. -/
public theorem hypertrees_fixed_order_partition [Finite E] [Finite W] [DecidableEq E]
    {I : Set (E × W)} (hc : (incidenceGraph I).Connected) (order : E ↪ ℕ) (c : E → ℤ) :
    ∃! x, x ∈ hypertrees I ∧ InInterval (hypertrees I) order c x := by
  classical
  obtain ⟨T, hsub, htree⟩ := hc.exists_isTree_le
  let _ := Fintype.ofFinite T.edgeSet
  have hne : (hypertrees I).Nonempty := by
    refine ⟨_, T.edgeFinset, ⟨?_, ?_⟩, rfl⟩
    · rw [coe_edgeFinset]
      exact edgeSet_mono hsub
    · simpa only [coe_edgeFinset, fromEdgeSet_edgeSet] using htree
  have hfin : (hypertrees I).Finite := (Set.finite_range (hypertreeVector (W := W))).subset <| by
    intro x hx
    obtain ⟨B, _, hB⟩ := hx
    exact ⟨B, hB⟩
  let _ := Fintype.ofFinite E
  apply existsUnique_mem_interval_fixed_order hfin hne _ order c
  intro x y hx hy i hi
  exact hypertrees_symmetricExchange hc i hx hy hi

/-- At a skipped or forced incidence of adjacent hypertrees, the emerald label
can replace either endpoint of the transfer. The two moves are realized in the
remaining incidence graph. -/
private theorem hypertree_adjacent_transfers_of_forced_incidence
    [Finite E] [Finite W] [DecidableEq E] {R : Set (E × W)}
    {B C : Finset (Sym2 (E ⊕ W))} (hB : SpanningTree R B) (hC : SpanningTree R C)
    {p q g : E} {v : W}
    (hadj : hypertreeVector C = transfer (hypertreeVector B) p q)
    (hdecision : (s(Sum.inl g, Sum.inr v) ∉ B ∧
      ∀ D, SpanningTree R D → emeraldDegree D = emeraldDegree C →
        s(Sum.inl g, Sum.inr v) ∈ D) ∨
      (s(Sum.inl g, Sum.inr v) ∉ C ∧
        ∀ D, SpanningTree R D → emeraldDegree D = emeraldDegree B →
          s(Sum.inl g, Sum.inr v) ∈ D)) :
    transfer (hypertreeVector B) p g ∈ hypertrees R ∧
      transfer (hypertreeVector B) g q ∈ hypertrees R := by
  classical
  have hR := hB.2.connected.mono
    ((incidenceGraph R).fromEdgeSet_le.mpr (Set.sdiff_subset.trans hB.1))
  have forward {H K : Finset (Sym2 (E ⊕ W))} (hH : SpanningTree R H) (hK : SpanningTree R K)
      {i j : E} (hstep : hypertreeVector K = transfer (hypertreeVector H) i j)
      (hmiss : s(Sum.inl g, Sum.inr v) ∉ H)
      (hforced : ∀ D, SpanningTree R D → emeraldDegree D = emeraldDegree K →
        s(Sum.inl g, Sum.inr v) ∈ D) :
      transfer (hypertreeVector H) i g ∈ hypertrees R ∧
        transfer (hypertreeVector K) g i ∈ hypertrees R := by
    obtain ⟨k, _, hk, H', K', hH'sub, hH'tree, hK'sub, hK'tree, _, _, hH'deg, hK'deg⟩ :=
      reciprocal_transfer_of_forced_incidence hR hH hK hmiss (hforced K hK rfl)
        (fun D hsub ht => hforced D ⟨hsub, ht⟩)
    have hki : k = i := by
      by_contra hne
      have hlt : hypertreeVector K k < hypertreeVector H k := by
        simpa [hypertreeVector] using hk
      rw [hstep, transfer] at hlt
      simp only [hne, ite_false, sub_zero] at hlt
      split at hlt <;> omega
    subst k
    exact ⟨⟨H', ⟨hH'sub, hH'tree⟩, hypertreeVector_transfer hH'deg⟩,
      ⟨K', ⟨hK'sub, hK'tree⟩, hypertreeVector_transfer hK'deg⟩⟩
  rcases hdecision with ⟨hsB, hforced⟩ | ⟨hsC, hforced⟩
  · obtain ⟨hp, hq⟩ := forward hB hC hadj hsB hforced
    refine ⟨hp, ?_⟩
    have heq : transfer (hypertreeVector C) g p = transfer (hypertreeVector B) g q := by
      rw [hadj]
      funext e
      simp only [transfer]
      omega
    exact heq ▸ hq
  · have hrev : hypertreeVector B = transfer (hypertreeVector C) q p := by
      funext e
      rw [hadj]
      simp only [transfer]
      omega
    obtain ⟨hp, hq⟩ := forward hC hB hrev hsC hforced
    refine ⟨?_, hq⟩
    have heq : transfer (hypertreeVector C) q g = transfer (hypertreeVector B) p g := by
      rw [hadj]
      funext e
      simp only [transfer]
      omega
    exact heq ▸ hp

/-- Two spanning realizations in the remaining incidence graph have disjoint ambient
activity intervals if their common prefix contains the label of a skipped/forced incidence. -/
private theorem hypertree_intervals_disjoint_of_forced_incidence
    [Fintype E] [Finite W] [DecidableEq E] {I R : Set (E × W)} (hRI : R ⊆ I)
    (hR : (incidenceGraph R).Connected) {B C : Finset (Sym2 (E ⊕ W))}
    (hB : SpanningTree R B) (hC : SpanningTree R C)
    {g : E} {v : W} (hsB : s(Sum.inl g, Sum.inr v) ∉ B)
    (hsC : s(Sum.inl g, Sum.inr v) ∈ C)
    (hforced : ∀ D, SpanningTree R D → emeraldDegree D = emeraldDegree C →
      s(Sum.inl g, Sum.inr v) ∈ D)
    {orderB orderC : E ↪ ℕ} {labels : Set E}
    (hp : CommonPrefix orderB orderC labels) (hg : g ∈ labels) :
    Disjoint {c | InInterval (hypertrees I) orderB c (hypertreeVector B)}
      {c | InInterval (hypertrees I) orderC c (hypertreeVector C)} := by
  have hle : incidenceGraph R ≤ incidenceGraph I := by
    intro a b hab
    cases a <;> cases b
    · exact hab
    · exact hRI hab
    · exact hRI hab
    · exact hab
  have liftTree {D} (hD : SpanningTree R D) : SpanningTree I D :=
    ⟨hD.1.trans (edgeSet_mono hle), hD.2⟩
  obtain ⟨j, _, hj, B', C', hB'sub, hB't, hC'sub, hC't, _, _, hB'd, hC'd⟩ :=
    reciprocal_transfer_of_forced_incidence hR hB hC hsB hsC
      (fun D hsub ht => hforced D ⟨hsub, ht⟩)
  apply intervals_disjoint_of_prefix_transfer (hypertrees_symmetricExchange (hR.mono hle) g)
    hp ⟨B, liftTree hB, rfl⟩ ⟨C, liftTree hC, rfl⟩ hg
    (show hypertreeVector C j < hypertreeVector B j by simpa [hypertreeVector] using hj)
  · exact ⟨B', liftTree ⟨hB'sub, hB't⟩, hypertreeVector_transfer hB'd⟩
  · exact ⟨C', liftTree ⟨hC'sub, hC't⟩, hypertreeVector_transfer hC'd⟩

end Incidence

section Ribbon

open SimpleGraph VioletJaegerActivities VioletJaegerTour
open D5.S3.Combinatorics.Matroids.Polymatroids.PartitionCountExchange (groupedCount)

variable {I V E : Type*} (R : Ribbon I V E)

/-- The concrete incidence relation selected by a ribbon incidence finset. -/
@[expose] public def incidencePairs (T : Finset I) : Set (E × V) :=
  (fun i => (R.emerald i, R.violet i)) '' (T : Set I)

/-- Swapping the colors identifies the ribbon and concrete incidence graphs. -/
@[expose] public def incidenceGraphIso (T : Finset I) :
    R.graph T ≃g incidenceGraph (incidencePairs R T) where
  toEquiv := Equiv.sumComm V E
  map_rel_iff' := by
    rintro (v | e) (w | f) <;>
      simp [Equiv.sumComm, Ribbon.graph, fromEdgeSet_adj, incidenceGraph, incidencePairs,
        Set.mem_image, and_comm]

/-- A ribbon incidence determines its unordered edge in the concrete graph. -/
@[expose] public def incidenceEdge
    (hinj : Function.Injective (fun i => (R.violet i, R.emerald i))) :
    I ↪ Sym2 (E ⊕ V) where
  toFun i := s(Sum.inl (R.emerald i), Sum.inr (R.violet i))
  inj' i j h := by
    obtain ⟨he, hv⟩ : R.emerald i = R.emerald j ∧ R.violet i = R.violet j := by
      simpa [Sym2.eq_iff] using h
    exact hinj (Prod.ext hv he)

variable {R} (hinj : Function.Injective (fun i => (R.violet i, R.emerald i)))

/-- The edge set of the concrete graph consists exactly of the mapped incidences. -/
public theorem edgeSet_incidencePairs (T : Finset I) :
    (incidenceGraph (incidencePairs R T)).edgeSet =
      ↑(T.map (incidenceEdge R hinj)) := by
  ext edge
  induction edge using Sym2.ind with
  | h a b =>
    simp only [mem_edgeSet, Finset.mem_coe, Finset.mem_map]
    change (incidenceGraph (incidencePairs R T)).Adj a b ↔
      ∃ i ∈ T, s(Sum.inl (R.emerald i), Sum.inr (R.violet i)) = s(a, b)
    cases a <;> cases b <;> simp [incidenceGraph, incidencePairs, and_comm]

/-- The graph recovered from the mapped finset is the concrete incidence graph. -/
public theorem fromEdgeSet_map_incidenceEdge (T : Finset I) :
    fromEdgeSet (↑(T.map (incidenceEdge R hinj)) : Set (Sym2 (E ⊕ V))) =
      incidenceGraph (incidencePairs R T) := by
  rw [← edgeSet_incidencePairs hinj, fromEdgeSet_edgeSet]

/-- Mapping incidences preserves and reflects spanning trees in any ambient selection. -/
public theorem spanningTree_map_incidenceEdge_iff {A T : Finset I} :
    SpanningTree (incidencePairs R A) (T.map (incidenceEdge R hinj)) ↔
      T ⊆ A ∧ (R.graph T).IsTree := by
  rw [SpanningTree, edgeSet_incidencePairs hinj, fromEdgeSet_map_incidenceEdge hinj,
    ← (incidenceGraphIso R T).isTree_iff]
  exact and_congr_left' (Finset.coe_subset.trans Finset.map_subset_map)

/-- Pull back a concrete edge finset inside the selected ambient incidences. -/
@[expose] public noncomputable def incidencePreimage (A : Finset I)
    (B : Finset (Sym2 (E ⊕ V))) : Finset I := by
  classical
  exact A.filter fun i => incidenceEdge R hinj i ∈ B

private theorem incidencePreimage_subset (A : Finset I) (B : Finset (Sym2 (E ⊕ V))) :
    incidencePreimage hinj A B ⊆ A := by
  classical
  exact Finset.filter_subset _ _

/-- Mapping the pullback recovers an edge finset contained in the ambient graph. -/
public theorem map_incidencePreimage {A : Finset I} {B : Finset (Sym2 (E ⊕ V))}
    (hB : (B : Set (Sym2 (E ⊕ V))) ⊆ (incidenceGraph (incidencePairs R A)).edgeSet) :
    (incidencePreimage hinj A B).map (incidenceEdge R hinj) = B := by
  classical
  rw [edgeSet_incidencePairs hinj] at hB
  ext edge
  constructor
  · intro he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
    exact (Finset.mem_filter.mp hi).2
  · intro he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (hB he)
    exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩, rfl⟩

/-- An ambient edge finset is represented by a selection of the ribbon incidences. -/
private theorem exists_incidenceSelection {A : Finset I} {B : Finset (Sym2 (E ⊕ V))}
    (hB : (B : Set (Sym2 (E ⊕ V))) ⊆ (incidenceGraph (incidencePairs R A)).edgeSet) :
    ∃ T : Finset I, T ⊆ A ∧ T.map (incidenceEdge R hinj) = B :=
  ⟨incidencePreimage hinj A B, incidencePreimage_subset hinj A B,
    map_incidencePreimage hinj hB⟩

/-- The degree vector counts exactly the selected incidences at each emerald vertex. -/
public theorem emeraldDegree_map_incidenceEdge [DecidableEq E] (T : Finset I) (g : E) :
    emeraldDegree (T.map (incidenceEdge R hinj)) g = groupedCount R.emerald T g := by
  have hsub : (↑(T.map (incidenceEdge R hinj)) : Set (Sym2 (E ⊕ V))) ⊆
      (incidenceGraph (incidencePairs R T)).edgeSet := (edgeSet_incidencePairs hinj T).ge
  rw [← groupedCount_eq_emeraldDegree g hsub]
  rw [groupedCount, Finset.filter_map, Finset.card_map]
  rfl

/-- The same incidence count, shifted by one, gives the concrete hypertree coordinate. -/
public theorem hypertreeVector_map_incidenceEdge [DecidableEq E] (T : Finset I) (g : E) :
    hypertreeVector (T.map (incidenceEdge R hinj)) g = groupedCount R.emerald T g - 1 := by
  rw [hypertreeVector, emeraldDegree_map_incidenceEdge hinj]

include hinj in
/-- The degree fiber over a concrete hypertree vector is exactly the ribbon spanning-tree fiber. -/
public theorem mem_hypertrees_iff_exists_incidenceTree [DecidableEq E]
    {A : Finset I} {x : E → ℤ} :
    x ∈ hypertrees (incidencePairs R A) ↔
      ∃ T : Finset I, T ⊆ A ∧ (R.graph T).IsTree ∧
        ∀ g, groupedCount R.emerald T g - 1 = x g := by
  constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨T, _, rfl⟩ := exists_incidenceSelection hinj hB.1
    obtain ⟨hTA, htree⟩ := (spanningTree_map_incidenceEdge_iff hinj).mp hB
    exact ⟨T, hTA, htree, fun g => (hypertreeVector_map_incidenceEdge hinj T g).symm⟩
  · rintro ⟨T, hTA, htree, hx⟩
    exact ⟨_, (spanningTree_map_incidenceEdge_iff hinj).mpr ⟨hTA, htree⟩,
      funext fun g => (hypertreeVector_map_incidenceEdge hinj T g).trans (hx g)⟩

/-- Tours reading the same darts through time `n` have the same ordered first-label prefix.
The common prefix includes the label read at `n`. -/
public theorem firstLabelOrder_ordered_prefix [DecidableEq I] [Fintype E]
    {T U : Finset I} {base : Dart I} {n : ℕ}
    (hT : ∀ g, ∃ k, R.label T base k = g) (hU : ∀ g, ∃ k, R.label U base k = g)
    (hp : ∀ k ≤ n, R.visit T base k = R.visit U base k) :
    let orderT := R.firstLabelOrder T base hT
    let orderU := R.firstLabelOrder U base hU
    ∃ pre tailT tailU : List E,
      orderedLabels orderT = pre ++ tailT ∧ orderedLabels orderU = pre ++ tailU ∧
      R.label T base n ∈ pre ∧ CommonPrefix orderT orderU {g | g ∈ pre} := by
  dsimp only
  obtain ⟨hmem, hrank, hlabel⟩ := R.firstLabelOrder_prefix hT hU hp
  obtain ⟨pre, tailT, tailU, hpreT, hpreU, hpre⟩ :=
    orderedLabels_split_of_rank_agreement hmem hrank
  refine ⟨pre, tailT, tailU, hpreT, hpreU, (hpre _).mpr hlabel, ⟨?_, ?_⟩⟩
  · intro i j hi hj
    exact (hpre j).mpr (hj.le.trans ((hpre i).mp hi))
  · intro i hi j
    have hiT := (hpre i).mp hi
    have hiU := (hmem i).mp hiT
    constructor
    · intro hj
      rwa [← hrank i hiT, ← hrank j (hj.le.trans hiT)]
    · intro hj
      rwa [hrank i hiT, hrank j ((hmem j).mpr (hj.le.trans hiU))]

private theorem concrete_forced_incidence [DecidableEq E]
    {S T : Finset I} {e : I}
    (hforce : ∀ D : Finset I, D ⊆ S → (R.graph D).IsTree →
      groupedCount R.emerald D = groupedCount R.emerald T → e ∈ D)
    {B : Finset (Sym2 (E ⊕ V))} (hB : SpanningTree (incidencePairs R S) B)
    (hdeg : emeraldDegree B = emeraldDegree (T.map (incidenceEdge R hinj))) :
    incidenceEdge R hinj e ∈ B := by
  obtain ⟨D, hDS, rfl⟩ := exists_incidenceSelection hinj hB.1
  have hDtree := ((spanningTree_map_incidenceEdge_iff hinj).mp hB).2
  apply (Finset.mem_map' _).mpr (hforce D hDS hDtree ?_)
  funext g
  simpa only [emeraldDegree_map_incidenceEdge hinj] using congrFun hdeg g

private theorem incidencePairs_mono {S A : Finset I} (hSA : S ⊆ A) :
    incidencePairs R S ⊆ incidencePairs R A :=
  Set.image_mono (Finset.coe_subset.mpr hSA)

private theorem incidenceGraph_mono {S A : Set (E × V)} (hSA : S ⊆ A) :
    incidenceGraph S ≤ incidenceGraph A := by
  intro a b hab
  cases a <;> cases b
  · exact hab
  · exact hSA hab
  · exact hSA hab
  · exact hab

include hinj in
private theorem forced_incidence_in_remaining
    [Finite I] [DecidableEq I] [Finite E] [DecidableEq E] [Finite V]
    {A T : Finset I} (hTA : T ⊆ A) (hT : (R.graph T).IsTree)
    {base : Dart I} {n : ℕ} (hJT : R.IsVioletJaeger T base)
    (hkeep : (R.visit T base n).1 ∈ T) (hviolet : (R.visit T base n).2 = false) :
    ∀ D : Finset I, D ⊆ R.remaining A T base n → (R.graph D).IsTree →
      groupedCount R.emerald D = groupedCount R.emerald T → (R.visit T base n).1 ∈ D := by
  classical
  intro D hDS hD hdeg
  let e := (R.visit T base n).1
  let K := T.map (incidenceEdge R hinj)
  let C := D.map (incidenceEdge R hinj)
  let G := fromEdgeSet (K : Set (Sym2 (E ⊕ V)))
  let F := G.deleteEdges {incidenceEdge R hinj e}
  have hF : F = incidenceGraph (incidencePairs R (T.erase e)) := by
    change (fromEdgeSet (K : Set (Sym2 (E ⊕ V)))).deleteEdges {incidenceEdge R hinj e} = _
    rw [deleteEdges_fromEdgeSet, ← Finset.coe_erase, ← Finset.map_erase,
      fromEdgeSet_map_incidenceEdge hinj]
  let g : E ⊕ V := Sum.inl (R.emerald e)
  let v : E ⊕ V := Sum.inr (R.violet e)
  let U := (F.connectedComponentMk g).supp
  have hKT : SpanningTree (incidencePairs R (R.remaining A T base n)) K :=
    (spanningTree_map_incidenceEdge_iff hinj).mpr ⟨R.subset_remaining hTA base n, hT⟩
  have hCT : SpanningTree (incidencePairs R (R.remaining A T base n)) C :=
    (spanningTree_map_incidenceEdge_iff hinj).mpr ⟨hDS, hD⟩
  have heK : incidenceEdge R hinj e ∈ K := (Finset.mem_map' _).mpr hkeep
  have hadj : G.Adj g v :=
    (fromEdgeSet_adj _).mpr ⟨heK, by simp [g, v]⟩
  have ⟨hg, hv, hKU⟩ : g ∈ U ∧ v ∉ U ∧ (G.induce U).IsTree :=
    induce_delete_edge_component_isTree hKT.2.isAcyclic hadj
  have hreach (w : V ⊕ E) :
      (Equiv.sumComm V E w) ∈ U ↔
        (R.graph (T.erase e)).Reachable (Sum.inr (R.emerald e)) w := by
    change _ ∈ (F.connectedComponentMk g).supp ↔ _
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, hF]
    exact (Iso.reachable_iff (φ := incidenceGraphIso R (T.erase e))
      (u := w) (v := Sum.inr (R.emerald e))).trans ⟨Reachable.symm, Reachable.symm⟩
  have hcut : ∀ ⦃f w⦄, (f, w) ∈ incidencePairs R (R.remaining A T base n) →
      Sum.inl f ∈ U → Sum.inr w ∉ U →
      s(Sum.inl f, Sum.inr w) = incidenceEdge R hinj e := by
    rintro _ _ ⟨j, hj, ⟨⟩⟩ hjin hjout
    have hje : j = e := by
      by_contra hne
      exact R.crossing_deleted_before_violet_visit hinj hT.isAcyclic hJT hkeep hviolet
        j hne ((hreach (Sum.inr (R.emerald j))).mp hjin)
        (fun h => hjout ((hreach (Sum.inl (R.violet j))).mpr h)) hj
    subst j
    rfl
  have hdegree : emeraldDegree C = emeraldDegree K := by
    funext f
    simpa only [C, K, emeraldDegree_map_incidenceEdge hinj] using congrFun hdeg f
  exact (Finset.mem_map' _).mp
    (forced_incidence_of_emerald_cut hKT.1 hCT.1 hCT.2.isAcyclic hg hv
      hcut hKU heK hdegree)

/-- A skipped incidence separates the two tour intervals when every spanning tree of
the retaining degree in the common remaining graph must keep that incidence. -/
public theorem ribbon_intervals_disjoint_of_forced_incidence
    [Finite I] [DecidableEq I] [Finite E] [DecidableEq E] [Finite V]
    {A T U : Finset I} (hTA : T ⊆ A) (hUA : U ⊆ A)
    (hT : (R.graph T).IsTree) (hU : (R.graph U).IsTree)
    {base : Dart I} {n : ℕ}
    (hp : ∀ k ≤ n, R.visit T base k = R.visit U base k)
    (hd : ∀ k < n, ((R.visit T base k).1 ∈ T ↔ (R.visit T base k).1 ∈ U))
    (hskip : (R.visit T base n).1 ∉ T) (hkeep : (R.visit T base n).1 ∈ U)
    (hforced : ∀ D : Finset I, D ⊆ R.remaining A T base n → (R.graph D).IsTree →
      groupedCount R.emerald D = groupedCount R.emerald U → (R.visit T base n).1 ∈ D) :
    Disjoint
      {c | InInterval (hypertrees (incidencePairs R A))
        (R.firstLabelOrder T base (R.exists_label_of_isTree T hinj hT base)) c
        (hypertreeVector (T.map (incidenceEdge R hinj)))}
      {c | InInterval (hypertrees (incidencePairs R A))
        (R.firstLabelOrder U base (R.exists_label_of_isTree U hinj hU base)) c
        (hypertreeVector (U.map (incidenceEdge R hinj)))} := by
  let _ := Fintype.ofFinite E
  let S := R.remaining A T base n
  let e := (R.visit T base n).1
  have hTS : T ⊆ S := R.subset_remaining hTA base n
  have hUS : U ⊆ S := by
    change U ⊆ R.remaining A T base n
    rw [R.remaining_eq A (fun k hk => hp k hk.le) hd]
    exact R.subset_remaining hUA base n
  have hSA : incidencePairs R S ⊆ incidencePairs R A :=
    incidencePairs_mono (Finset.filter_subset _ _)
  have hBT := (spanningTree_map_incidenceEdge_iff hinj).mpr ⟨hTS, hT⟩
  have hBU := (spanningTree_map_incidenceEdge_iff hinj).mpr ⟨hUS, hU⟩
  have hconn := hBT.2.connected.mono
    ((incidenceGraph _).fromEdgeSet_le.mpr (Set.sdiff_subset.trans hBT.1))
  obtain ⟨pre, _, _, _, _, he, hpre⟩ := firstLabelOrder_ordered_prefix
    (R.exists_label_of_isTree T hinj hT base) (R.exists_label_of_isTree U hinj hU base) hp
  apply hypertree_intervals_disjoint_of_forced_incidence hSA hconn hBT hBU
    (fun h => hskip ((Finset.mem_map' (incidenceEdge R hinj) (a := e)).mp h))
    ((Finset.mem_map' (incidenceEdge R hinj) (a := e)).mpr hkeep) _ hpre he
  exact fun B hB hdeg => concrete_forced_incidence hinj hforced hB hdeg

/-- A spanning selection whose tour reads each omitted incidence first at its violet end. -/
public abbrev VioletTree [DecidableEq I] (R : Ribbon I V E) (A : Finset I) (base : Dart I) :=
  {T : Finset I // T ⊆ A ∧ (R.graph T).IsTree ∧ R.IsVioletJaeger T base}

include hinj in
private theorem violet_divergence
    [Finite I] [DecidableEq I] [Finite E] [DecidableEq E] [Finite V]
    {A : Finset I} {base : Dart I} (T U : VioletTree R A base) (hne : T ≠ U) :
    ∃ n, (∀ k ≤ n, R.visit T.val base k = R.visit U.val base k) ∧
      (∀ k < n, ((R.visit T.val base k).1 ∈ T.val ↔ (R.visit T.val base k).1 ∈ U.val)) ∧
      let e := (R.visit T.val base n).1
      let S := R.remaining A T.val base n
      let forced := fun K : Finset I => ∀ D : Finset I, D ⊆ S → (R.graph D).IsTree →
        groupedCount R.emerald D = groupedCount R.emerald K → e ∈ D
      (e ∉ T.val ∧ e ∈ U.val ∧ forced U.val) ∨ (e ∉ U.val ∧ e ∈ T.val ∧ forced T.val) := by
  classical
  obtain ⟨n, hp, hd, hdiff, hcolor⟩ := R.violet_first_divergence
    (R.tour_isCycleOn_univ_of_isTree T.val hinj T.property.2.1)
    (fun h => hne (Subtype.ext h)) T.property.2.2 U.property.2.2
  refine ⟨n, hp, hd, ?_⟩
  dsimp only
  by_cases hT : (R.visit T.val base n).1 ∈ T.val
  · have hU : (R.visit T.val base n).1 ∉ U.val := fun h => hdiff (iff_of_true hT h)
    exact Or.inr ⟨hU, hT, forced_incidence_in_remaining hinj T.property.1
      T.property.2.1 T.property.2.2 hT hcolor⟩
  · have hU : (R.visit T.val base n).1 ∈ U.val := by
      by_contra h
      exact hdiff (iff_of_false hT h)
    refine Or.inl ⟨hT, hU, ?_⟩
    rw [R.remaining_eq A (fun k hk => hp k hk.le) hd, hp n le_rfl]
    exact forced_incidence_in_remaining hinj U.property.1 U.property.2.1 U.property.2.2
      (hp n le_rfl ▸ hU) (hp n le_rfl ▸ hcolor)

include hinj in
/-- A degree vector determines at most one violet Jaeger spanning tree. -/
public theorem violetTree_eq_of_groupedCount_eq
    [Finite I] [DecidableEq I] [Finite E] [DecidableEq E] [Finite V]
    {A : Finset I} {base : Dart I} {T U : VioletTree R A base}
    (hdeg : groupedCount R.emerald T.val = groupedCount R.emerald U.val) : T = U := by
  classical
  by_contra hne
  obtain ⟨n, hp, hd, hdecision⟩ := violet_divergence hinj T U hne
  have hTS := R.subset_remaining T.property.1 base n
  have hUS : U.val ⊆ R.remaining A T.val base n := by
    rw [R.remaining_eq A (fun k hk => hp k hk.le) hd]
    exact R.subset_remaining U.property.1 base n
  rcases hdecision with ⟨hs, _, hf⟩ | ⟨hs, _, hf⟩
  · exact hs (hf T.val hTS T.property.2.1 hdeg)
  · exact hs (hf U.val hUS U.property.2.1 hdeg.symm)

private theorem groupedCount_emerald_eq [DecidableEq E] (T : Finset I) (g : E) :
    groupedCount R.emerald T g = (R.emeraldDegree T g : ℤ) := by
  unfold groupedCount Ribbon.emeraldDegree
  congr 2
  ext i
  simp only [Finset.mem_filter]

/-- Each hypertree of the full ribbon incidence graph has a unique violet representative
from the given base dart. -/
public theorem existsUnique_violetTree_of_mem_hypertrees
    [Fintype I] [DecidableEq I] [Finite E] [Finite V]
    (base : Dart I) {x : E → ℤ} (hx : x ∈ hypertrees (incidencePairs R Finset.univ)) :
    ∃! T : VioletTree R Finset.univ base,
      hypertreeVector (T.val.map (incidenceEdge R hinj)) = x := by
  classical
  obtain ⟨T, _, hT, hvector⟩ := (mem_hypertrees_iff_exists_incidenceTree hinj).mp hx
  obtain ⟨U, hU, hdegree, hJaeger⟩ := R.exists_violetJaeger_of_isTree base hinj hT
  let rep : VioletTree R Finset.univ base := ⟨U, Finset.subset_univ _, hU, hJaeger⟩
  have hrep : hypertreeVector (rep.val.map (incidenceEdge R hinj)) = x := by
    funext g
    rw [hypertreeVector_map_incidenceEdge hinj, groupedCount_emerald_eq, hdegree g,
      ← groupedCount_emerald_eq]
    exact hvector g
  refine ⟨rep, hrep, fun W hW => violetTree_eq_of_groupedCount_eq hinj ?_⟩
  funext g
  have heq := congrFun (hW.trans hrep.symm) g
  rw [hypertreeVector_map_incidenceEdge hinj, hypertreeVector_map_incidenceEdge hinj] at heq
  omega

/-- The lattice interval of a violet Jaeger tree uses its own first-incidence order,
with transfers tested against all hypertrees of the ambient graph. -/
@[expose] public def violetInterval [Finite I] [DecidableEq I] [DecidableEq E]
    {A : Finset I} {base : Dart I} (T : VioletTree R A base) : Set (E → ℤ) :=
  {c | InInterval (hypertrees (incidencePairs R A))
    (R.firstLabelOrder T.val base (R.exists_label_of_isTree T.val hinj T.property.2.1 base)) c
    (hypertreeVector (T.val.map (incidenceEdge R hinj)))}

/-- Distinct violet Jaeger trees have disjoint lattice intervals. -/
public theorem violetIntervals_disjoint
    [Finite I] [DecidableEq I] [Finite E] [DecidableEq E] [Finite V]
    {A : Finset I} {base : Dart I} {T U : VioletTree R A base} (hne : T ≠ U) :
    Disjoint (violetInterval hinj T) (violetInterval hinj U) := by
  obtain ⟨n, hp, hd, hdecision⟩ := violet_divergence hinj T U hne
  rcases hdecision with ⟨hs, hk, hf⟩ | ⟨hs, hk, hf⟩
  · exact ribbon_intervals_disjoint_of_forced_incidence hinj T.property.1 U.property.1
      T.property.2.1 U.property.2.1 hp hd hs hk hf
  · apply Disjoint.symm
    have hm (k : ℕ) (hkn : k < n) :
        (R.visit U.val base k).1 ∈ U.val ↔ (R.visit U.val base k).1 ∈ T.val := by
      rw [← hp k hkn.le]
      exact (hd k hkn).symm
    apply ribbon_intervals_disjoint_of_forced_incidence hinj U.property.1 T.property.1
      U.property.2.1 T.property.2.1 (fun k hk => (hp k hk).symm) hm
      (hp n le_rfl ▸ hs) (hp n le_rfl ▸ hk)
    rw [← R.remaining_eq A (fun k hk => hp k hk.le) hd, ← hp n le_rfl]
    exact hf

private theorem violet_adjacent_prefix_transfers
    [Finite I] [DecidableEq I] [Fintype E] [DecidableEq E] [Finite V]
    {A : Finset I} {base : Dart I} {T U : VioletTree R A base} (hne : T ≠ U) {p q : E}
    (hadj : hypertreeVector (U.val.map (incidenceEdge R hinj)) =
      transfer (hypertreeVector (T.val.map (incidenceEdge R hinj))) p q) :
    ∃ (pre tailT tailU : List E) (g : E),
      orderedLabels (R.firstLabelOrder T.val base
        (R.exists_label_of_isTree T.val hinj T.property.2.1 base)) = pre ++ tailT ∧
      orderedLabels (R.firstLabelOrder U.val base
        (R.exists_label_of_isTree U.val hinj U.property.2.1 base)) = pre ++ tailU ∧ g ∈ pre ∧
      transfer (hypertreeVector (T.val.map (incidenceEdge R hinj))) p g ∈
        hypertrees (incidencePairs R A) ∧
      transfer (hypertreeVector (T.val.map (incidenceEdge R hinj))) g q ∈
        hypertrees (incidencePairs R A) := by
  obtain ⟨n, hp, hd, hdecision⟩ := violet_divergence hinj T U hne
  let S := R.remaining A T.val base n
  let e := (R.visit T.val base n).1
  have hUS : U.val ⊆ S := by
    change U.val ⊆ R.remaining A T.val base n
    rw [R.remaining_eq A (fun k hk => hp k hk.le) hd]
    exact R.subset_remaining U.property.1 base n
  have hBT := (spanningTree_map_incidenceEdge_iff hinj).mpr
    ⟨R.subset_remaining T.property.1 base n, T.property.2.1⟩
  have hBU := (spanningTree_map_incidenceEdge_iff hinj).mpr ⟨hUS, U.property.2.1⟩
  obtain ⟨pre, tailT, tailU, hpreT, hpreU, hg, _⟩ := firstLabelOrder_ordered_prefix
    (R.exists_label_of_isTree T.val hinj T.property.2.1 base)
    (R.exists_label_of_isTree U.val hinj U.property.2.1 base) hp
  have hdecision' :
      (incidenceEdge R hinj e ∉ T.val.map (incidenceEdge R hinj) ∧
        ∀ D, SpanningTree (incidencePairs R S) D →
          emeraldDegree D = emeraldDegree (U.val.map (incidenceEdge R hinj)) →
          incidenceEdge R hinj e ∈ D) ∨
      (incidenceEdge R hinj e ∉ U.val.map (incidenceEdge R hinj) ∧
        ∀ D, SpanningTree (incidencePairs R S) D →
          emeraldDegree D = emeraldDegree (T.val.map (incidenceEdge R hinj)) →
          incidenceEdge R hinj e ∈ D) := by
    rcases hdecision with ⟨hs, _, hf⟩ | ⟨hs, _, hf⟩
    · exact Or.inl ⟨fun h => hs ((Finset.mem_map' _).mp h),
        fun _ => concrete_forced_incidence hinj hf⟩
    · exact Or.inr ⟨fun h => hs ((Finset.mem_map' _).mp h),
        fun _ => concrete_forced_incidence hinj hf⟩
  obtain ⟨h₁, h₂⟩ := hypertree_adjacent_transfers_of_forced_incidence hBT hBU hadj hdecision'
  have hle : incidenceGraph (incidencePairs R S) ≤ incidenceGraph (incidencePairs R A) :=
    incidenceGraph_mono (incidencePairs_mono (Finset.filter_subset _ _))
  have lift {x} (hx : x ∈ hypertrees (incidencePairs R S)) :
      x ∈ hypertrees (incidencePairs R A) := by
    obtain ⟨B, hB, rfl⟩ := hx
    exact ⟨B, ⟨hB.1.trans (edgeSet_mono hle), hB.2⟩, rfl⟩
  exact ⟨pre, tailT, tailU, R.emerald e, hpreT, hpreU, hg, lift h₁, lift h₂⟩

/-- The violet tour intervals of a finite connected ribbon incidence graph partition
the integer lattice of emerald coordinates at the given base dart. -/
public theorem violetIntervals_partition
    [Fintype I] [DecidableEq I] [Finite E] [DecidableEq E] [Finite V]
    {base : Dart I} (hc : (R.graph Finset.univ).Connected)
    (c : E → ℤ) : ∃! T : VioletTree R Finset.univ base, c ∈ violetInterval hinj T := by
  classical
  let _ := Fintype.ofFinite E
  let A : Finset I := Finset.univ
  let H := hypertrees (incidencePairs R A)
  let vector := fun T : VioletTree R A base => hypertreeVector (T.val.map (incidenceEdge R hinj))
  have hconn : (incidenceGraph (incidencePairs R A)).Connected :=
    (incidenceGraphIso R A).connected_iff.mp hc
  have hne : H.Nonempty := by
    obtain ⟨G, hGA, hG⟩ := hconn.exists_isTree_le
    let _ := Fintype.ofFinite G.edgeSet
    refine ⟨hypertreeVector G.edgeFinset, G.edgeFinset, ⟨?_, ?_⟩, rfl⟩
    · rw [coe_edgeFinset]
      exact edgeSet_mono hGA
    · simpa only [coe_edgeFinset, fromEdgeSet_edgeSet] using hG
  have hfin : H.Finite := (Set.finite_range (hypertreeVector (W := V))).subset <| by
    rintro x ⟨B, _, hB⟩
    exact ⟨B, hB⟩
  have hrealize (x : E → ℤ) (hx : x ∈ H) : ∃ T, vector T = x := by
    exact (existsUnique_violetTree_of_mem_hypertrees hinj base hx).exists
  obtain ⟨x₀, hx₀⟩ := hne
  let rep (x : E → ℤ) : VioletTree R A base :=
    if hx : x ∈ H then (hrealize x hx).choose else (hrealize x₀ hx₀).choose
  have hvector {x} (hx : x ∈ H) : vector (rep x) = x := by
    simpa [rep, hx] using (hrealize x hx).choose_spec
  let order (x : E → ℤ) := R.firstLabelOrder (rep x).val base
    (R.exists_label_of_isTree (rep x).val hinj (rep x).property.2.1 base)
  have hp : PrefixTransfer H order := by
    intro x p q hx hpq hy
    have hneq : rep x ≠ rep (transfer x p q) := by
      intro h
      have heq : x = transfer x p q :=
        (hvector hx).symm.trans ((congrArg vector h).trans (hvector hy))
      have he : x p = x p - 1 := by simpa [transfer, hpq] using congrFun heq p
      omega
    have hadj : vector (rep (transfer x p q)) = transfer (vector (rep x)) p q := by
      rw [hvector hy, hvector hx]
    obtain ⟨pre, tailT, tailU, g, hpreT, hpreU, hg, h₁, h₂⟩ :=
      violet_adjacent_prefix_transfers hinj hneq hadj
    change transfer (vector (rep x)) p g ∈ H at h₁
    change transfer (vector (rep x)) g q ∈ H at h₂
    rw [hvector hx] at h₁ h₂
    exact ⟨pre, tailT, tailU, g, hpreT, hpreU, hg, fun _ _ => ⟨h₁, h₂⟩⟩
  obtain ⟨x, hx, hcx⟩ := exists_nearest_mem_interval hfin ⟨x₀, hx₀⟩
    (hypertrees_symmetricExchange hconn (R.emerald base.1)) hp c
  have hrepCx : c ∈ violetInterval hinj (rep x) := by
    change InInterval H (order x) c (vector (rep x))
    rwa [hvector hx.1]
  refine ⟨rep x, hrepCx, fun U hU => ?_⟩
  by_contra hne
  exact (Set.disjoint_left.mp (violetIntervals_disjoint hinj hne)) hU hrepCx

end Ribbon

section Polynomial

open SimpleGraph VioletJaegerActivities VioletJaegerTour
open D5.S3.Combinatorics.TothmereszActivitySeries

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Internal activity forbids transfers out to an earlier label. External activity
forbids transfers in from an earlier label. The order may depend on the center. -/
@[expose] public noncomputable def orderedActivities (H : Finset (L → ℤ))
    (order : H → L ↪ ℕ) : Activities H where
  internal x i := @decide (∀ j, order x j < order x i → transfer x.val i j ∉ H)
    (Classical.propDecidable _)
  external x i := @decide (∀ j, order x j < order x i → transfer x.val j i ∉ H)
    (Classical.propDecidable _)

omit [Fintype L] in
private theorem contains_orderedActivities {H : Finset (L → ℤ)}
    (order : H → L ↪ ℕ) (x : H) (c : L → ℤ) :
    (orderedActivities H order).Contains x c ↔ InInterval (H : Set (L → ℤ)) (order x) c x.val := by
  simp only [Activities.Contains, allowed, Set.mem_ofPred_eq, orderedActivities, decide_eq_true_eq,
    InInterval, Finset.mem_coe, sub_neg, sub_pos]

private theorem orderedActivities_isNearest {H : Finset (L → ℤ)}
    (hex : SymmetricExchange (H : Set (L → ℤ))) (order : H → L ↪ ℕ) :
    (orderedActivities H order).IsNearest := by
  intro x c hxc y
  have hnear := isNearest_of_mem_interval hex x.property
    ((contains_orderedActivities order x c).mp hxc)
  have hdist (z : L → ℤ) : (l1Distance z c : ℤ) = distance c z := by
    simp only [l1Distance, distance, Nat.cast_sum, Int.natCast_natAbs, abs_sub_comm (c _) (z _)]
  exact_mod_cast (hdist x.val).trans_le ((hnear.2 y.val y.property).trans_eq (hdist y.val).symm)

variable {I V E : Type*} (R : Ribbon I V E)

/-- The finite family of all integer degree-minus-one hypertree vectors of the ribbon. -/
@[expose] public noncomputable def ribbonHypertrees [Fintype I] [Finite E] [Finite V] :
    Finset (E → ℤ) := by
  classical
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite V
  have hfin : (hypertrees (incidencePairs R Finset.univ)).Finite :=
    (Set.finite_range (hypertreeVector (W := V))).subset <| by
      rintro x ⟨B, _, hB⟩
      exact ⟨B, hB⟩
  exact hfin.toFinset

private theorem coe_ribbonHypertrees [Fintype I] [Finite E] [Finite V] :
    (ribbonHypertrees R : Set (E → ℤ)) = hypertrees (incidencePairs R Finset.univ) := by
  unfold ribbonHypertrees
  exact Set.Finite.coe_toFinset _

variable {R} (hinj : Function.Injective (fun i => (R.violet i, R.emerald i)))
variable [Fintype I] [DecidableEq I] [Finite E] [Finite V]

omit [DecidableEq I] in
private theorem mem_hypertrees_of_center (x : ribbonHypertrees R) :
    x.val ∈ hypertrees (incidencePairs R Finset.univ) := by
  rw [← coe_ribbonHypertrees]
  exact x.property

private noncomputable def violetRepresentative (base : Dart I) (x : ribbonHypertrees R) :
    VioletTree R Finset.univ base :=
  (existsUnique_violetTree_of_mem_hypertrees hinj base (mem_hypertrees_of_center x)).exists.choose

private theorem violetRepresentative_vector (base : Dart I) (x : ribbonHypertrees R) :
    hypertreeVector ((violetRepresentative hinj base x).val.map (incidenceEdge R hinj)) = x.val :=
  (existsUnique_violetTree_of_mem_hypertrees hinj base
    (mem_hypertrees_of_center x)).exists.choose_spec

private noncomputable def violetOrder (base : Dart I) (x : ribbonHypertrees R) : E ↪ ℕ :=
  let T := violetRepresentative hinj base x
  R.firstLabelOrder T.val base (R.exists_label_of_isTree T.val hinj T.property.2.1 base)

/-- The embedding activities use the first occurrence of the emerald endpoint of the
current incidence in the hypertree's violet Jaeger tour from `base`. -/
public noncomputable def violetActivities [DecidableEq E] (base : Dart I) :
    Activities (ribbonHypertrees R) :=
  orderedActivities (ribbonHypertrees R) (violetOrder hinj base)

private theorem contains_violetActivities [DecidableEq E] (base : Dart I)
    (x : ribbonHypertrees R) (c : E → ℤ) :
    (violetActivities hinj base).Contains x c ↔
      c ∈ violetInterval hinj (violetRepresentative hinj base x) := by
  rw [violetActivities, contains_orderedActivities, coe_ribbonHypertrees]
  change InInterval _ (violetOrder hinj base x) c x.val ↔
    InInterval _ (violetOrder hinj base x) c _
  rw [violetRepresentative_vector]

private theorem violetActivities_partitions [DecidableEq E] {base : Dart I}
    (hc : (R.graph Finset.univ).Connected) : (violetActivities hinj base).Partitions := by
  intro c
  obtain ⟨T, hT, huniq⟩ := violetIntervals_partition hinj (base := base) hc c
  let vector (U : VioletTree R Finset.univ base) :=
    hypertreeVector (U.val.map (incidenceEdge R hinj))
  have hx : vector T ∈ (ribbonHypertrees R : Set (E → ℤ)) := by
    rw [coe_ribbonHypertrees]
    exact ⟨_, (spanningTree_map_incidenceEdge_iff hinj).mpr ⟨T.property.1, T.property.2.1⟩, rfl⟩
  let x : ribbonHypertrees R := ⟨vector T, hx⟩
  have hrep : violetRepresentative hinj base x = T :=
    (existsUnique_violetTree_of_mem_hypertrees hinj base (mem_hypertrees_of_center x)).unique
      (violetRepresentative_vector hinj base x) rfl
  refine ⟨x, (contains_violetActivities hinj base x c).mpr (hrep.symm ▸ hT), ?_⟩
  intro y hy
  have hyT := huniq _ ((contains_violetActivities hinj base y c).mp hy)
  exact Subtype.ext ((violetRepresentative_vector hinj base y).symm.trans (congrArg vector hyT))

omit [DecidableEq I] in
private theorem fixedActivities_partitions [DecidableEq E]
    (hc : (incidenceGraph (incidencePairs R Finset.univ)).Connected) (order : E ↪ ℕ) :
    (orderedActivities (ribbonHypertrees R) (fun _ => order)).Partitions := by
  intro c
  obtain ⟨x, ⟨hx, hxc⟩, huniq⟩ := hypertrees_fixed_order_partition hc order c
  let center : ribbonHypertrees R := ⟨x, by
    change x ∈ (ribbonHypertrees R : Set (E → ℤ))
    rwa [coe_ribbonHypertrees]⟩
  refine ⟨center, (contains_orderedActivities _ _ _).mpr ?_, ?_⟩
  · rwa [coe_ribbonHypertrees]
  · intro y hy
    have hyc := (contains_orderedActivities _ _ _).mp hy
    rw [coe_ribbonHypertrees] at hyc
    exact Subtype.ext (huniq y.val ⟨mem_hypertrees_of_center y, hyc⟩)

/-- Tóthmérész's violet first-incidence activities give the two-variable hypertree
Tutte polynomial for any fixed emerald order and any base dart of the ribbon graph.
See arXiv:2310.20639v2, §5. -/
public theorem violetActivityPolynomial_eq_fixedOrder [Fintype E] [DecidableEq E]
    (base : Dart I) (hc : (R.graph Finset.univ).Connected) (order : E ↪ ℕ) :
    (violetActivities hinj base).polynomial =
      (orderedActivities (ribbonHypertrees R) (fun _ => order)).polynomial := by
  let _ := Fintype.ofFinite V
  have hconn := (incidenceGraphIso R Finset.univ).connected_iff.mp hc
  have hex : SymmetricExchange (ribbonHypertrees R : Set (E → ℤ)) := by
    rw [coe_ribbonHypertrees]
    exact hypertrees_symmetricExchange hconn (R.emerald base.1)
  have htotal (x : ribbonHypertrees R) : ∑ g, x.val g = (Fintype.card V : ℤ) - 1 := by
    obtain ⟨T, _, hT, hvector⟩ := (mem_hypertrees_iff_exists_incidenceTree hinj).mp
      (mem_hypertrees_of_center x)
    rw [← R.sum_emeraldDegree_sub_one_of_isTree hinj hT]
    exact Finset.sum_congr rfl fun g _ => (hvector g).symm.trans (by rw [groupedCount_emerald_eq])
  exact (violetActivities hinj base).polynomial_eq _ (fun x y => (htotal x).trans (htotal y).symm)
    (violetActivities_partitions hinj hc) (fixedActivities_partitions hconn order)
    (orderedActivities_isNearest hex _) (orderedActivities_isNearest hex _)

end Polynomial

end D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerIntervals
