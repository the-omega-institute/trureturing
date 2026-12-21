/- GID: D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Graphic bases and incidence exchanges for violet Jaeger tours. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import D5.S3.Combinatorics.Matroids.Polymatroids.PartitionCountExchange
public import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Data.Fintype.Sum

/-! # Graphic exchange for violet Jaeger trees -/

@[expose] public section

namespace D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerActivities

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private theorem selected_edgeSet {B : Set (Sym2 V)} (hB : B ⊆ G.edgeSet) :
    (fromEdgeSet B).edgeSet = B := by
  rw [edgeSet_fromEdgeSet]
  exact Set.Subset.antisymm Set.sdiff_subset
    (fun _ he => ⟨he, G.not_isDiag_of_mem_edgeSet (hB he)⟩)

private theorem selected_le {B : Set (Sym2 V)} (hB : B ⊆ G.edgeSet) :
    fromEdgeSet B ≤ G :=
  edgeSet_subset_edgeSet.mp ((selected_edgeSet hB).trans_subset hB)

private theorem walk_has_crossing {F T : SimpleGraph V} {u v : V} (w : T.Walk u v)
    (hn : ¬ F.Reachable u v) :
    ∃ a b, T.Adj a b ∧ ¬ F.Reachable a b := by
  induction w with
  | nil => exact (hn SimpleGraph.Reachable.rfl).elim
  | @cons a b c hab w ih =>
    by_cases hr : F.Reachable a b
    · exact ih (fun hbc => hn (hr.trans hbc))
    · exact ⟨a, b, hab, hr⟩

variable [Finite V]

/-- Spanning trees of a finite connected graph satisfy edge exchange. -/
theorem spanningTree_exchange (hG : G.Connected) :
    Matroid.ExchangeProperty (fun B : Set (Sym2 V) => B ⊆ G.edgeSet ∧ (fromEdgeSet B).IsTree) := by
  classical
  intro B C hB hC e he
  induction e using Sym2.ind with
  | h u v =>
    let F := fromEdgeSet (B \ {s(u, v)})
    have hFle : F ≤ fromEdgeSet B := fromEdgeSet_mono Set.sdiff_subset
    have hBridge := isAcyclic_iff_forall_isBridge.mp hB.2.isAcyclic
      (show s(u, v) ∈ (fromEdgeSet B).edgeSet by rw [selected_edgeSet hB.1]; exact he.1)
    have hn : ¬ F.Reachable u v := by
      simpa only [F, deleteEdges, selected_edgeSet hB.1, fromEdgeSet_sdiff]
        using isBridge_iff.mp hBridge
    obtain ⟨w⟩ := hC.2.connected u v
    obtain ⟨a, b, hab, hcross⟩ := walk_has_crossing w hn
    have hfC : s(a, b) ∈ C := ((fromEdgeSet_adj _).mp hab).1
    have hfF : s(a, b) ∉ B \ {s(u, v)} := fun hm =>
      hcross ((fromEdgeSet_adj _).mpr ⟨hm, hab.ne⟩).reachable
    have hfB : s(a, b) ∉ B := fun hm =>
      hfF ⟨hm, fun h => he.2 (by simpa only [Set.mem_singleton_iff.mp h] using hfC)⟩
    let D := insert s(a, b) (B \ {s(u, v)})
    have hD : D ⊆ G.edgeSet := Set.insert_subset (hC.1 hfC)
      (Set.sdiff_subset.trans hB.1)
    have hDacyc : (fromEdgeSet D).IsAcyclic := by
      change (fromEdgeSet ({s(a, b)} ∪ (B \ {s(u, v)}))).IsAcyclic
      rw [fromEdgeSet_union, sup_comm]
      exact (hB.2.isAcyclic.anti hFle).sup_edge_of_not_reachable hcross
    obtain ⟨T, hDT, _, hT⟩ := hG.exists_isTree_le_of_le_of_isAcyclic
      (selected_le hD) hDacyc
    have hBTcard : B.ncard = T.edgeSet.ncard := by
      have hb := (isTree_iff_connected_and_card.mp hB.2).2
      have ht := (isTree_iff_connected_and_card.mp hT).2
      rw [selected_edgeSet hB.1] at hb
      simpa only [Nat.card_coe_set_eq, Nat.add_right_cancel_iff] using hb.trans ht.symm
    have hDcard : D.ncard = B.ncard := by
      rw [show D = insert s(a, b) (B \ {s(u, v)}) from rfl,
        Set.ncard_insert_of_notMem hfF, Set.ncard_sdiff_singleton_add_one he.1]
    have hDeq : D = T.edgeSet := Set.eq_of_subset_of_ncard_le
      (by simpa only [selected_edgeSet hD] using edgeSet_mono hDT)
      (hDcard.trans hBTcard).ge
    refine ⟨s(a, b), ⟨hfC, hfB⟩, hD, ?_⟩
    change (fromEdgeSet D).IsTree
    rwa [hDeq, fromEdgeSet_edgeSet]

/-- The graphic matroid of a finite connected graph, with the actual edges as ground. -/
noncomputable def graphicMatroid (G : SimpleGraph V) (hG : G.Connected) : Matroid (Sym2 V) :=
  Matroid.ofIsBaseOfFinite (Set.toFinite G.edgeSet)
    (fun B => B ⊆ G.edgeSet ∧ (fromEdgeSet B).IsTree)
    (by
      obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
      exact ⟨T.edgeSet, edgeSet_mono hTG, by simpa only [fromEdgeSet_edgeSet] using hT⟩)
    (spanningTree_exchange hG) (fun _ hB => hB.1)

/-- Graphic bases are exactly the ambient edge subsets forming spanning trees. -/
theorem graphicMatroid_isBase (hG : G.Connected) (B : Set (Sym2 V)) :
    (graphicMatroid G hG).IsBase B ↔ B ⊆ G.edgeSet ∧ (fromEdgeSet B).IsTree :=
  Iff.rfl

omit [Finite V] in
/-- Deleting an edge of a forest separates its endpoints. The original forest
induces a tree on the resulting component of the first endpoint. -/
theorem induce_delete_edge_component_isTree (hG : G.IsAcyclic) {u v : V} (huv : G.Adj u v) :
    let U := ((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp
    u ∈ U ∧ v ∉ U ∧ (G.induce U).IsTree := by
  let F := G.deleteEdges {s(u, v)}
  let C := F.connectedComponentMk u
  have hu : u ∈ C.supp := rfl
  have hv : v ∉ C.supp := by
    intro hv
    have he : s(u, v) ∈ G.edgeSet := huv
    have hBridge := isAcyclic_iff_forall_isBridge.mp hG he
    exact isBridge_iff.mp hBridge (C.reachable_of_mem_supp hu hv)
  have hFG : F ≤ G := deleteEdges_le _
  have hle : C.toSimpleGraph ≤ G.induce C.supp := fun _ _ h => hFG h
  exact ⟨hu, hv, C.connected_toSimpleGraph.mono hle, hG.induce C.supp⟩

#print axioms induce_delete_edge_component_isTree


section Incidence

open D5.S3.Combinatorics.Matroids.Polymatroids.PartitionCountExchange

variable {E W : Type*}

/-- The incidence graph on disjoint emerald and violet vertex types. -/
def incidenceGraph (I : Set (E × W)) : SimpleGraph (E ⊕ W) where
  Adj x y := match x, y with
    | .inl e, .inr w | .inr w, .inl e => (e, w) ∈ I
    | _, _ => False
  symm := ⟨by rintro (e | w) (f | v) h <;> exact h⟩
  loopless := ⟨by rintro (e | w) h <;> exact h⟩

/-- Label a cross-color edge by its emerald vertex. The value on violet pairs is unused. -/
def emeraldLabel (fallback : E) : Sym2 (E ⊕ W) → E :=
  Sym2.lift ⟨fun x y => match x, y with
    | .inl e, .inr _ | .inr _, .inl e => e
    | _, _ => fallback,
    by rintro (e | w) (f | v) <;> rfl⟩

private theorem emeraldLabel_eq_iff {I : Set (E × W)} {edge : Sym2 (E ⊕ W)}
    (he : edge ∈ (incidenceGraph I).edgeSet) (fallback a : E) :
    emeraldLabel fallback edge = a ↔ Sum.inl a ∈ edge := by
  induction edge using Sym2.ind with
  | h x y =>
    rw [mem_edgeSet] at he
    rcases x with e | w <;> rcases y with f | v
    · exact False.elim he
    · change e = a ↔ Sum.inl a ∈ s(Sum.inl e, Sum.inr v)
      simp [eq_comm]
    · change f = a ↔ Sum.inl a ∈ s(Sum.inr w, Sum.inl f)
      simp [eq_comm]
    · exact False.elim he

/-- The emerald degree is the number of edges incident to the emerald vertex. -/
noncomputable def emeraldDegree (B : Finset (Sym2 (E ⊕ W))) (a : E) : ℤ :=
  ((fromEdgeSet (B : Set (Sym2 (E ⊕ W)))).incidenceSet (.inl a)).ncard

/-- Partition counts on a selected incidence subgraph are its actual emerald degrees. -/
theorem groupedCount_eq_emeraldDegree [DecidableEq E] {I : Set (E × W)}
    (fallback : E) {B : Finset (Sym2 (E ⊕ W))}
    (hB : (B : Set (Sym2 (E ⊕ W))) ⊆ (incidenceGraph I).edgeSet) :
    groupedCount (emeraldLabel fallback) B = emeraldDegree B := by
  funext a
  have heq : ((B.filter (fun edge => emeraldLabel fallback edge = a) :
      Finset (Sym2 (E ⊕ W))) : Set (Sym2 (E ⊕ W))) =
      (fromEdgeSet (B : Set (Sym2 (E ⊕ W)))).incidenceSet (.inl a) := by
    ext edge
    rw [Finset.mem_coe, Finset.mem_filter]
    change (_ ∧ _) ↔ edge ∈ (fromEdgeSet (B : Set (Sym2 (E ⊕ W)))).edgeSet ∧ _
    rw [selected_edgeSet hB]
    exact and_congr_right fun he => emeraldLabel_eq_iff (hB he) fallback a
  simp only [groupedCount, emeraldDegree, ← heq, Set.ncard_coe_finset]

/-- If the retaining edges induce a tree on a vertex set, their emerald degree sum
there counts the internal tree edges and the unique outgoing emerald incidence.
An acyclic realization with the same degrees must therefore retain that incidence. -/
theorem forced_incidence_of_emerald_cut [Finite E] [Finite W] {R : Set (E × W)}
    {K C : Finset (Sym2 (E ⊕ W))}
    (hK : (K : Set (Sym2 (E ⊕ W))) ⊆ (incidenceGraph R).edgeSet)
    (hC : (C : Set (Sym2 (E ⊕ W))) ⊆ (incidenceGraph R).edgeSet)
    (hCacyclic : (fromEdgeSet (C : Set (Sym2 (E ⊕ W)))).IsAcyclic)
    {U : Set (E ⊕ W)} {g : E} {v : W}
    (hg : Sum.inl g ∈ U) (hv : Sum.inr v ∉ U)
    (hcut : ∀ ⦃e w⦄, (e, w) ∈ R → Sum.inl e ∈ U → Sum.inr w ∉ U →
      s(Sum.inl e, Sum.inr w) = s(Sum.inl g, Sum.inr v))
    (hKU : ((fromEdgeSet (K : Set (Sym2 (E ⊕ W)))).induce U).IsTree)
    (hsK : s(Sum.inl g, Sum.inr v) ∈ K)
    (hdeg : emeraldDegree C = emeraldDegree K) :
    s(Sum.inl g, Sum.inr v) ∈ C := by
  classical
  let : Fintype E := Fintype.ofFinite E
  let : Fintype W := Fintype.ofFinite W
  have : Nonempty U := ⟨⟨Sum.inl g, hg⟩⟩
  let pivot : Sym2 (E ⊕ W) := s(Sum.inl g, Sum.inr v)
  let labels := Finset.univ.filter (fun e : E => Sum.inl e ∈ U)
  let counted (B : Finset (Sym2 (E ⊕ W))) := B.filter (fun a => emeraldLabel g a ∈ labels)
  let internal (B : Finset (Sym2 (E ⊕ W))) := B ∩ U.toFinset.sym2
  have count_eq_sum {B : Finset (Sym2 (E ⊕ W))}
      (hB : (B : Set (Sym2 (E ⊕ W))) ⊆ (incidenceGraph R).edgeSet) :
      ((counted B).card : ℤ) = ∑ e ∈ labels, emeraldDegree B e := by
    rw [← groupedCount_eq_emeraldDegree g hB]
    simp only [groupedCount, counted]
    exact_mod_cast (Finset.sum_card_fiberwise_eq_card_filter B labels (emeraldLabel g)).symm
  have counted_eq {B : Finset (Sym2 (E ⊕ W))}
      (hB : (B : Set (Sym2 (E ⊕ W))) ⊆ (incidenceGraph R).edgeSet) :
      counted B = internal B ∪ (B ∩ {pivot}) := by
    ext a
    simp only [counted, internal, labels, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_inter, Finset.mem_singleton, ← and_or_left]
    refine and_congr_right fun ha => ?_
    have endpoints : ∃ e w, (e, w) ∈ R ∧ a = s(Sum.inl e, Sum.inr w) := by
      have hR := hB ha
      induction a using Sym2.ind with
      | h x y =>
        rw [mem_edgeSet] at hR
        rcases x with e | w <;> rcases y with f | v
        · exact False.elim hR
        · exact ⟨e, v, hR, rfl⟩
        · exact ⟨f, w, hR, Sym2.eq_swap⟩
        · exact False.elim hR
    obtain ⟨e, w, hew, rfl⟩ := endpoints
    change Sum.inl e ∈ U ↔ s(Sum.inl e, Sum.inr w) ∈ U.toFinset.sym2 ∨ _ = pivot
    rw [Finset.mk_mem_sym2_iff, Set.mem_toFinset, Set.mem_toFinset]
    constructor
    · intro he
      by_cases hw : Sum.inr w ∈ U
      · exact Or.inl ⟨he, hw⟩
      · exact Or.inr (hcut hew he hw)
    · rintro (⟨he, _⟩ | hp)
      · exact he
      · change Sum.inl (emeraldLabel g s(Sum.inl e, Sum.inr w)) ∈ U
        rw [hp]
        exact hg
  have internal_card {B : Finset (Sym2 (E ⊕ W))}
      (hB : (B : Set (Sym2 (E ⊕ W))) ⊆ (incidenceGraph R).edgeSet) :
      (internal B).card = ((fromEdgeSet (B : Set (Sym2 (E ⊕ W)))).induce U).edgeFinset.card := by
    let G := fromEdgeSet (B : Set (Sym2 (E ⊕ W)))
    have hEdges : @edgeFinset _ G (fintypeEdgeSet G) = B := by
      apply Finset.coe_injective
      rw [coe_edgeFinset, selected_edgeSet hB]
    have hMap := congrArg Finset.card (map_edgeFinset_induce (s := U) (G := G))
    rw [Finset.card_map, hEdges] at hMap
    exact hMap.symm
  by_contra hsC
  have hKcount : (counted K).card = (internal K).card + 1 := by
    have hinter : K ∩ {pivot} = {pivot} := Finset.inter_eq_right.mpr (by simpa using hsK)
    have hp : pivot ∉ internal K := by
      simp [internal, pivot, hv]
    rw [counted_eq hK, hinter, Finset.union_singleton, Finset.card_insert_of_notMem hp]
  have hCcount : counted C = internal C := by
    have hinter : C ∩ {pivot} = ∅ := by simp [pivot, hsC]
    rw [counted_eq hC, hinter, Finset.union_empty]
  have hEqInt : ((counted C).card : ℤ) = (counted K).card := by
    rw [count_eq_sum hC, count_eq_sum hK, hdeg]
  have hEq : (counted C).card = (counted K).card := by exact_mod_cast hEqInt
  have hKsize := hKU.card_edgeFinset
  obtain ⟨T, hCT, _, hT⟩ := (connected_top (V := U)).exists_isTree_le_of_le_of_isAcyclic
    le_top (hCacyclic.induce U)
  have hCsize := Finset.card_mono (edgeFinset_mono hCT)
  have hTsize := hT.card_edgeFinset
  rw [hCcount, hKcount, internal_card hC, internal_card hK] at hEq
  omega

#print axioms forced_incidence_of_emerald_cut

/-- The first differing incidence permits reciprocal emerald-degree transfers when
every spanning realization of the retaining degrees in the remaining graph uses it. -/
theorem reciprocal_transfer_of_forced_incidence [Finite E] [Finite W] [DecidableEq E] {I : Set (E × W)}
    (hI : (incidenceGraph I).Connected) {H K : Finset (Sym2 (E ⊕ W))}
    (hH : (H : Set (Sym2 (E ⊕ W))) ⊆ (incidenceGraph I).edgeSet ∧
      (fromEdgeSet (H : Set (Sym2 (E ⊕ W)))).IsTree)
    (hK : (K : Set (Sym2 (E ⊕ W))) ⊆ (incidenceGraph I).edgeSet ∧
      (fromEdgeSet (K : Set (Sym2 (E ⊕ W)))).IsTree)
    {g : E} {v : W}
    (hsH : s(Sum.inl g, Sum.inr v) ∉ H) (hsK : s(Sum.inl g, Sum.inr v) ∈ K)
    (hforced : ∀ C : Finset (Sym2 (E ⊕ W)),
      (C : Set (Sym2 (E ⊕ W))) ⊆ (incidenceGraph I).edgeSet →
      (fromEdgeSet (C : Set (Sym2 (E ⊕ W)))).IsTree →
      emeraldDegree C = emeraldDegree K → s(Sum.inl g, Sum.inr v) ∈ C) :
    ∃ j : E, j ≠ g ∧ emeraldDegree K j < emeraldDegree H j ∧
      ∃ H' K' : Finset (Sym2 (E ⊕ W)),
        (H' : Set (Sym2 (E ⊕ W))) ⊆ (incidenceGraph I).edgeSet ∧
        (fromEdgeSet (H' : Set (Sym2 (E ⊕ W)))).IsTree ∧
        (K' : Set (Sym2 (E ⊕ W))) ⊆ (incidenceGraph I).edgeSet ∧
        (fromEdgeSet (K' : Set (Sym2 (E ⊕ W)))).IsTree ∧
        s(Sum.inl g, Sum.inr v) ∈ H' ∧ s(Sum.inl g, Sum.inr v) ∉ K' ∧
        emeraldDegree H' = transfer (emeraldDegree H) j g ∧
        emeraldDegree K' = transfer (emeraldDegree K) g j := by
  letI := Fintype.ofFinite E
  letI := Fintype.ofFinite W
  obtain ⟨j, hj, hgt, H', K', hH', hK', hsH', hsK', hHt, hKt⟩ :=
    refined_singleton_exchange (graphicMatroid (incidenceGraph I) hI) (emeraldLabel g)
      H K ((graphicMatroid_isBase hI _).mpr hH) ((graphicMatroid_isBase hI _).mpr hK)
      _ hsH hsK (fun C hC hcounts => by
        obtain ⟨hsub, htree⟩ := (graphicMatroid_isBase hI _).mp hC
        rw [groupedCount_eq_emeraldDegree g hsub, groupedCount_eq_emeraldDegree g hK.1]
          at hcounts
        exact hforced C hsub htree hcounts)
  obtain ⟨hH'sub, hH'tree⟩ := (graphicMatroid_isBase hI _).mp hH'
  obtain ⟨hK'sub, hK'tree⟩ := (graphicMatroid_isBase hI _).mp hK'
  change j ≠ g at hj
  rw [groupedCount_eq_emeraldDegree g hH.1, groupedCount_eq_emeraldDegree g hK.1] at hgt
  rw [groupedCount_eq_emeraldDegree g hH'sub,
    groupedCount_eq_emeraldDegree g hH.1] at hHt
  rw [groupedCount_eq_emeraldDegree g hK'sub,
    groupedCount_eq_emeraldDegree g hK.1] at hKt
  exact ⟨j, hj, hgt, H', K', hH'sub, hH'tree, hK'sub, hK'tree, hsH', hsK', hHt, hKt⟩

end Incidence

end D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerActivities
