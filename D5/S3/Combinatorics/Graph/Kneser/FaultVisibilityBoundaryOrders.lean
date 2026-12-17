/- GID: D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Exact mutual and outer Kneser visibility at the orders k+7 and k+8. -/

import D5.S3.Combinatorics.Graph.Kneser.CiceroneHighFaultMutualCounting
import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityBelowCutoff
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Star

/-! Omega original.

The omitted pairs of a hypothetical larger selection can be padded with
isolated ground vertices while preserving the active-triple constraints.
The resulting selection at order k+9 contradicts the below-cutoff maximum.
Omitting a star, cycle, or path gives the attaining selections.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
open Finset
open scoped BigOperators

noncomputable section

variable {n p k t d : ℕ}

theorem choose_ge_pred (hn : 1 ≤ n) : n - 1 ≤ n.choose 2 := by
  have hs : n = (n - 1) + 1 := by omega
  conv_rhs => rw [hs, Nat.choose_succ_succ, Nat.choose_one_right]
  omega

theorem budget_six_le (hn : k + 6 ≤ n) :
    k + 1 + (commonNeighborCount n - (k + 1)) = commonNeighborCount n := by
  have h := choose_ge_pred (n := n - 3) (by omega)
  unfold commonNeighborCount
  omega

private theorem budget (hn : k + 7 ≤ n) :
    k + 1 + (commonNeighborCount n - (k + 1)) = commonNeighborCount n :=
  budget_six_le (by omega)

private abbrev internal (Y : Finset (Edge n)) (T : Finset (Fin n)) := Y ∩ pairs T

abbrev OmissionFeasible (Y : Finset (Edge n)) (t k : ℕ) :=
  ∀ T : Finset (Fin n), T.card = 3 → t + (internal Y T).card ≤ 3 →
    k + 1 ≤ (residual Y T).card

private theorem pair_partition (Y P : Finset (Edge n)) :
    ((univ \ Y) ∩ P).card + (Y ∩ P).card = P.card := by
  have heq : (univ \ Y) ∩ P = P \ Y := by
    ext e
    simp [and_comm]
  rw [heq, inter_comm Y P, card_sdiff_add_card_inter]

theorem tripleFeasible_compl_of_budget
    (hb : k + 1 + (commonNeighborCount n - (k + 1)) = commonNeighborCount n)
    (Y : Finset (Edge n)) :
    TripleFeasible (univ \ Y) t (commonNeighborCount n - (k + 1)) ↔
      OmissionFeasible Y t k := by
  have hact (T : Finset (Fin n)) (hT : T.card = 3) :
      ((univ \ Y).filter (fun e => e.val ⊆ T)).card + (Y ∩ pairs T).card = 3 := by
    have heq : (univ \ Y) ∩ pairs T = (univ \ Y).filter (fun e => e.val ⊆ T) := by
      ext e
      simp only [mem_inter, mem_pairs, mem_filter]
    have h := pair_partition Y (pairs T)
    rw [heq, card_pairs, hT] at h
    exact h
  constructor
  · intro h T hT ha
    have h' := h T hT (show t ≤ ((univ \ Y).filter (fun e => e.val ⊆ T)).card by
      have := hact T hT
      change t + (Y ∩ pairs T).card ≤ 3 at ha
      omega)
    have hres := residual_complement_count Y hT
    omega
  · intro h T hT ha
    have h' := h T hT (show t + (Y ∩ pairs T).card ≤ 3 by
      have := hact T hT
      omega)
    have hres := residual_complement_count Y hT
    omega

private theorem tripleFeasible_compl (hn : k + 7 ≤ n) (Y : Finset (Edge n)) :
    TripleFeasible (univ \ Y) t (commonNeighborCount n - (k + 1)) ↔
      OmissionFeasible Y t k :=
  tripleFeasible_compl_of_budget (budget hn) Y

/-- Transport a ground pair along an embedding of ground vertices. -/
private def mapEdge (f : Fin n ↪ Fin p) : Edge n ↪ Edge p where
  toFun e := ⟨e.val.map f, by rw [card_map, e.property]⟩
  inj' a b h := Subtype.ext (Finset.map_injective f (congrArg Subtype.val h))

private def closed (Y : Finset (Edge n)) (v : Fin n) : Finset (Fin n) :=
  insert v ((Y.filter (fun e => v ∈ e.val)).biUnion (fun e => e.val.erase v))

private theorem closed_card_le (Y : Finset (Edge n)) (v : Fin n) :
    (closed Y v).card ≤ (Y.filter (fun e => v ∈ e.val)).card + 1 := by
  let I := Y.filter (fun e => v ∈ e.val)
  change (closed Y v).card ≤ I.card + 1
  calc
    _ ≤ (I.biUnion (fun e => e.val.erase v)).card + 1 := card_insert_le _ _
    _ ≤ (∑ e ∈ I, (e.val.erase v).card) + 1 := Nat.add_le_add_right card_biUnion_le _
    _ = _ := by
      congr 1
      calc
        _ = ∑ _e ∈ I, 1 := sum_congr rfl (fun e he => by
          rw [card_erase_of_mem (mem_filter.mp he).2, e.property])
        _ = _ := by simp

private theorem exists_outside_closed (Y : Finset (Edge n)) (S : Finset (Fin n))
    (hS : S.card < 3) (hn : 2 * (d + 1) < n) (hd : ∀ v, (Y.filter (fun e => v ∈ e.val)).card ≤ d) :
    ∃ x, x ∉ S ∧ ∀ e ∈ Y, x ∈ e.val → ¬ e.val ⊆ insert x S := by
  have hb : (S.biUnion (closed Y)).card ≤ 2 * (d + 1) := calc
    _ ≤ ∑ v ∈ S, (closed Y v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ S, (d + 1) := sum_le_sum (fun v _ => by
      have := closed_card_le Y v
      have := hd v
      omega)
    _ = S.card * (d + 1) := by simp
    _ ≤ 2 * (d + 1) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card
    (show (S.biUnion (closed Y)).card < (univ : Finset (Fin n)).card by
      simpa using lt_of_le_of_lt hb hn)
  refine ⟨x, fun hxS => hx (mem_biUnion.mpr ⟨x, hxS, mem_insert_self _ _⟩), ?_⟩
  intro e he hxe hsub
  have hcard : (e.val.erase x).card = 1 := by rw [card_erase_of_mem hxe, e.property]
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (e.val.erase x).card by omega)
  obtain ⟨hvx, hve⟩ := mem_erase.mp hv
  have hvS := (mem_insert.mp (hsub hve)).resolve_left hvx
  have hxc : x ∈ closed Y v := mem_insert_of_mem (mem_biUnion.mpr
    ⟨e, mem_filter.mpr ⟨he, hve⟩, mem_erase.mpr ⟨Ne.symm hvx, hxe⟩⟩)
  exact hx (mem_biUnion.mpr ⟨v, hvS, hxc⟩)

private theorem extend_triple (Y : Finset (Edge n)) (S : Finset (Fin n))
    (hS : S.card ≤ 3) (hn : 2 * (d + 1) < n) (hd : ∀ v, (Y.filter (fun e => v ∈ e.val)).card ≤ d) :
    ∃ U : Finset (Fin n), S ⊆ U ∧ U.card = 3 ∧ internal Y U = internal Y S := by
  by_cases h : S.card = 3
  · exact ⟨S, Subset.rfl, h, rfl⟩
  obtain ⟨x, hxS, hx⟩ := exists_outside_closed Y S (by omega) hn hd
  have hcard : (insert x S).card = S.card + 1 := card_insert_of_notMem hxS
  have heq : internal Y (insert x S) = internal Y S := by
    ext e
    simp only [mem_inter, mem_pairs]
    constructor
    · rintro ⟨he, hsub⟩
      refine ⟨he, fun v hv => (mem_insert.mp (hsub hv)).resolve_left ?_⟩
      rintro rfl
      exact hx e he hv hsub
    · rintro ⟨he, hsub⟩
      exact ⟨he, hsub.trans (subset_insert _ _)⟩
  obtain ⟨U, hsub, hU, hin⟩ := extend_triple Y (insert x S) (by omega) hn hd
  exact ⟨U, (subset_insert _ _).trans hsub, hU, hin.trans heq⟩
termination_by 3 - S.card

/-- Add isolated ground vertices to an omission family while preserving feasibility. -/
private theorem pad_omissions (f : Fin n ↪ Fin p) (hn : 2 * (d + 1) < n) (Y : Finset (Edge n))
    (hd : ∀ v, (Y.filter (fun e => v ∈ e.val)).card ≤ d) (hY : OmissionFeasible Y t k) :
    OmissionFeasible (Y.map (mapEdge f)) t k := by
  intro T hT hact
  -- Retain the old vertices of the padded triple and complete them in the old ground set.
  let S : Finset (Fin n) := univ.filter (fun v => f v ∈ T)
  have hS (v : Fin n) : v ∈ S ↔ f v ∈ T := by simp [S]
  have hmap : S.map f ⊆ T := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
    exact (hS w).mp hw
  have hSc : S.card ≤ 3 := by simpa [hT] using card_le_card hmap
  have hsub (e : Edge n) : (mapEdge f e).val ⊆ T ↔ e.val ⊆ S := by
    constructor
    · intro he v hv
      exact (hS v).mpr (he (mem_map.mpr ⟨v, hv, rfl⟩))
    · intro he v hv
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
      exact (hS w).mp (he hw)
  have hin : internal (Y.map (mapEdge f)) T = (internal Y S).map (mapEdge f) := by
    ext e
    simp only [mem_inter, mem_pairs, mem_map]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hs⟩
      exact ⟨e, ⟨he, (hsub e).mp hs⟩, rfl⟩
    · rintro ⟨e, ⟨he, hs⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, (hsub e).mpr hs⟩
  obtain ⟨U, hSU, hU, hsame⟩ := extend_triple Y S hSc hn hd
  rw [hin, card_map, ← hsame] at hact
  refine (hY U hU hact).trans ((card_map (f := mapEdge f)).symm.le.trans ?_)
  apply card_le_card
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := mem_map.mp he
  obtain ⟨heY, heU⟩ := mem_filter.mp he₀
  refine mem_filter.mpr ⟨mem_map.mpr ⟨e₀, heY, rfl⟩, Finset.disjoint_left.mpr ?_⟩
  intro v hv hvt
  obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
  exact Finset.disjoint_left.mp heU hw (hSU ((hS w).mpr hvt))

private def graphEdgeEmbedding (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ↥G.edgeFinset ↪ Edge n where
  toFun e := ⟨e.val.toFinset, G.card_toFinset_mem_edgeFinset e⟩
  inj' a b h := by
    apply Subtype.ext
    have he : a.val.toFinset = b.val.toFinset := congrArg Subtype.val h
    exact Sym2.ext (fun v => by simp only [← Sym2.mem_toFinset, he])

def graphOmissions (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Edge n) :=
  G.edgeFinset.attach.map (graphEdgeEmbedding G)

theorem graphOmissions_card (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (graphOmissions G).card = G.edgeFinset.card := by simp [graphOmissions]

section
open scoped Classical

theorem graphOmissions_roundtrip (G : SimpleGraph (Fin n)) :
    omittedGraph (graphOmissions G) = G := by
  ext a b
  change s(a,b) ∈ (omittedGraph (graphOmissions G)).edgeSet ↔ s(a,b) ∈ G.edgeSet
  rw [← SimpleGraph.mem_edgeFinset, omitted_mem, ← SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨e, he, hz⟩
    rw [graphOmissions, mem_map] at he
    obtain ⟨z, _, rfl⟩ := he
    change s(a,b).toFinset = z.val.toFinset at hz
    have heq : s(a,b) = z.val := Sym2.ext (fun v => by simp only [← Sym2.mem_toFinset, hz])
    rw [heq]
    exact z.property
  · intro hab
    let z : ↥G.edgeFinset := ⟨s(a,b), hab⟩
    exact ⟨graphEdgeEmbedding G z, mem_map.mpr ⟨z, mem_attach _ _, rfl⟩, rfl⟩

end

private theorem graphOmissions_degree (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    ((graphOmissions G).filter (fun e => v ∈ e.val)).card = G.degree v := by
  unfold graphOmissions
  rw [filter_map, card_map]
  change (G.edgeFinset.attach.filter (fun e : ↥G.edgeFinset => v ∈ e.val.toFinset)).card = _
  simp only [Sym2.mem_toFinset]
  rw [filter_attach (fun e : Sym2 (Fin n) => v ∈ e), card_map, card_attach,
    ← G.incidenceFinset_eq_filter, G.card_incidenceFinset_eq_degree]

private theorem star_omissions_eq (v : Fin n) :
    graphOmissions (SimpleGraph.starGraph v) = univ.filter (fun e => v ∈ e.val) := by
  ext e
  simp only [graphOmissions, mem_filter, mem_univ, true_and, mem_map, mem_attach]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨z, hz⟩ := z
    induction z using Sym2.inductionOn with
    | _ x y =>
      have hadj : (SimpleGraph.starGraph v).Adj x y := SimpleGraph.mem_edgeFinset.mp hz
      rcases (SimpleGraph.starGraph_adj.mp hadj).2 with rfl | rfl
      · exact Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)
      · exact Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)
  · intro hv
    obtain ⟨w, hwv, he⟩ := CiceroneHighFaultMutualCounting.other_endpoint hv
    have hadj : (SimpleGraph.starGraph v).Adj v w :=
      SimpleGraph.starGraph_adj.mpr ⟨hwv.symm, Or.inl rfl⟩
    exact ⟨⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr hadj⟩,
      Subtype.ext (Sym2.toFinset_mk_eq.trans he.symm)⟩

private theorem fan_card (v : Fin n) :
    ((univ : Finset (Edge n)).filter (fun e => v ∈ e.val)).card = n - 1 := by
  have heq :
      (graphOmissions (SimpleGraph.starGraph v)).filter (fun e => v ∈ e.val) =
        univ.filter (fun e => v ∈ e.val) := by
    rw [star_omissions_eq]
    ext e
    simp
  rw [← heq, graphOmissions_degree, SimpleGraph.degree_starGraph_center, Fintype.card_fin]

private theorem triple_active_of_pairs {Y : Finset (Edge n)} {T : Finset (Fin n)}
    (hT : T.card = 3) (h : t ≤ (pairs T \ Y).card) :
    t + (internal Y T).card ≤ 3 := by
  have hsum := card_sdiff_add_card_inter (pairs T) Y
  rw [inter_comm (pairs T) Y, card_pairs, hT] at hsum
  change t + (Y ∩ pairs T).card ≤ 3
  have h3 : (3 : ℕ).choose 2 = 3 := rfl
  omega

theorem meets_active_mutual (hn : 3 ≤ n) (Y : Finset (Edge n))
    (hY : Y.card = n - 2) (v : Fin n) :
    ∃ T : Finset (Fin n), T.card = 3 ∧ v ∈ T ∧ 2 + (internal Y T).card ≤ 3 := by
  let F := (univ : Finset (Edge n)).filter (fun e => v ∈ e.val)
  let L := F \ Y
  have hF : F.card = n - 1 := fan_card v
  have hpart := card_sdiff_add_card_inter F Y
  have hI : (F ∩ Y).card ≤ Y.card := card_le_card inter_subset_right
  by_cases hL : 1 < L.card
  · obtain ⟨e, he, g, hg, heg⟩ := one_lt_card.mp hL
    obtain ⟨heF, heY⟩ := mem_sdiff.mp he
    obtain ⟨hgF, hgY⟩ := mem_sdiff.mp hg
    obtain ⟨a, hav, hea⟩ := CiceroneHighFaultMutualCounting.other_endpoint (mem_filter.mp heF).2
    obtain ⟨b, hbv, hgb⟩ := CiceroneHighFaultMutualCounting.other_endpoint (mem_filter.mp hgF).2
    have hab : a ≠ b := fun h => heg (Subtype.ext (hea.trans (h ▸ hgb.symm)))
    let T : Finset (Fin n) := {v, a, b}
    have hT : T.card = 3 := by simp [T, hav.symm, hbv.symm, hab]
    refine ⟨T, hT, by simp [T], triple_active_of_pairs hT (Nat.succ_le_of_lt (one_lt_card.mpr
      ⟨e, mem_sdiff.mpr ⟨mem_pairs.mpr (by simp [hea, T, insert_subset]), heY⟩,
        g, mem_sdiff.mpr ⟨mem_pairs.mpr (by simp [hgb, T, insert_subset]), hgY⟩, heg⟩))⟩
  · -- With only one selected pair through v, every omitted pair contains v.
    have hLpos : 0 < L.card := by change L.card + (F ∩ Y).card = _ at hpart; omega
    obtain ⟨e, he⟩ := card_pos.mp hLpos
    obtain ⟨heF, heY⟩ := mem_sdiff.mp he
    obtain ⟨a, hav, hea⟩ := CiceroneHighFaultMutualCounting.other_endpoint (mem_filter.mp heF).2
    have hEq : F ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by
      change L.card + (F ∩ Y).card = _ at hpart
      omega)
    obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card
      (show ({v, a} : Finset (Fin n)).card < (univ : Finset (Fin n)).card by
        rw [card_pair hav.symm, card_univ, Fintype.card_fin]; omega)
    have hbv : b ≠ v := fun h => hb (by simp [h])
    have hba : b ≠ a := fun h => hb (by simp [h])
    let g : Edge n := ⟨{a, b}, card_pair hba.symm⟩
    have hvgn : v ∉ g.val := by simp [g, hav.symm, hbv.symm]
    have hgY : g ∉ Y := by
      intro hg
      have hg' : g ∈ F ∩ Y := by rwa [hEq]
      exact hvgn (mem_filter.mp (mem_inter.mp hg').1).2
    let T : Finset (Fin n) := {v, a, b}
    have hT : T.card = 3 := by simp [T, hav.symm, hbv.symm, hba.symm]
    refine ⟨T, hT, by simp [T], triple_active_of_pairs hT (Nat.succ_le_of_lt (one_lt_card.mpr
      ⟨e, mem_sdiff.mpr ⟨mem_pairs.mpr (by simp [hea, T, insert_subset]), heY⟩,
        g, mem_sdiff.mpr ⟨mem_pairs.mpr (by simp [g, T]), hgY⟩,
        fun h => hvgn (h ▸ (mem_filter.mp heF).2)⟩))⟩

theorem meets_active_outer_next (Y : Finset (Edge n))
    (hY : Y.card < (n - 1).choose 2) (v : Fin n) :
    ∃ T : Finset (Fin n), T.card = 3 ∧ v ∈ T ∧ 1 + (Y ∩ pairs T).card ≤ 3 := by
  let S := (univ : Finset (Fin n)).erase v
  have hS : S.card = n - 1 := by simp [S, card_erase_of_mem (mem_univ v)]
  obtain ⟨e, he, heY⟩ := exists_mem_notMem_of_card_lt_card
    (show Y.card < (pairs S).card by rwa [card_pairs, hS])
  have hv : v ∉ e.val := fun hv => (notMem_erase _ _) ((mem_pairs.mp he) hv)
  let T := insert v e.val
  have hT : T.card = 3 := by dsimp only [T]; rw [card_insert_of_notMem hv, e.property]
  exact ⟨T, hT, mem_insert_self _ _, triple_active_of_pairs hT
    (card_pos.mpr ⟨e, mem_sdiff.mpr ⟨mem_pairs.mpr (subset_insert _ _), heY⟩⟩)⟩

private theorem meets_active_outer (hn : 6 ≤ n) (Y : Finset (Edge n))
    (hY : Y.card ≤ n - 1) (v : Fin n) :
    ∃ T : Finset (Fin n), T.card = 3 ∧ v ∈ T ∧ 1 + (internal Y T).card ≤ 3 := by
  apply meets_active_outer_next Y _ v
  have hstep : n - 1 = (n - 2) + 1 := by omega
  have hstep' : n - 2 = (n - 3) + 1 := by omega
  rw [hstep, Nat.choose_succ_succ, Nat.choose_one_right,
    hstep', Nat.choose_succ_succ, Nat.choose_one_right]
  omega

theorem incident_bound (Y : Finset (Edge n)) (hY : OmissionFeasible Y t k)
    (hcover : ∀ v, ∃ T : Finset (Fin n), T.card = 3 ∧ v ∈ T ∧ t + (internal Y T).card ≤ 3)
    (v : Fin n) : (Y.filter (fun e => v ∈ e.val)).card + (k + 1) ≤ Y.card := by
  obtain ⟨T, hT, hv, ha⟩ := hcover v
  have hdis : Disjoint (Y.filter (fun e => v ∈ e.val)) (residual Y T) := by
    refine Finset.disjoint_left.mpr (fun e heI heR => ?_)
    exact Finset.disjoint_left.mp (mem_filter.mp heR).2 (mem_filter.mp heI).2 hv
  have hc := card_le_card
    (union_subset (filter_subset _ _) (filter_subset _ _) :
      Y.filter (fun e => v ∈ e.val) ∪ residual Y T ⊆ Y)
  rw [card_union_of_disjoint hdis] at hc
  exact (Nat.add_le_add_left (hY T hT ha) _).trans hc

private theorem forbidden_by_padding (hk : 60 ≤ k) (hn : k + 7 ≤ n) (hn' : n ≤ k + 9)
    (ht : t = 1 ∨ t = 2) (Y : Finset (Edge n)) (hcard : Y.card ≤ k + 6)
    (hcover : ∀ v, ∃ T : Finset (Fin n), T.card = 3 ∧ v ∈ T ∧ t + (internal Y T).card ≤ 3) :
    ¬ OmissionFeasible Y t k := by
  intro hf
  let f : Fin n ↪ Fin (k + 9) := ⟨Fin.castLE hn', Fin.castLE_injective _⟩
  let P := Y.map (mapEdge f)
  have hd (v : Fin n) : (Y.filter (fun e => v ∈ e.val)).card ≤ Y.card - (k + 1) := by
    have := incident_bound Y hf hcover v
    omega
  have hP : OmissionFeasible P t k := pad_omissions f (by omega) Y hd hf
  have hfeas := (tripleFeasible_compl (by omega : k + 7 ≤ k + 9) P).mpr hP
  have hb := budget (by omega : k + 7 ≤ k + 9)
  have hPcard : P.card = Y.card := card_map _
  have hXcard : ((univ : Finset (Edge (k + 9))) \ P).card = (k + 9).choose 2 - Y.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_finset_len,
      Fintype.card_fin, hPcard]
  have hc : (k + 8) ≤ (k + 9).choose 2 :=
    le_trans (by omega) (choose_ge_pred (n := k + 9) (by omega))
  have hup : ((univ : Finset (Edge (k + 9))) \ P).card ≤ (k + 9).choose 2 - k - 7 := by
    rcases ht with rfl | rfl
    · have hs := (outer_shortest_bridge _ hb).mpr hfeas
      exact (outer_below_cutoff_exact k (k + 9) hk (le_refl _) (by omega)).2 ⟨_, rfl, hs⟩
    · have hs := (mutual_shortest_bridge _ hb).mpr hfeas
      exact (mutual_below_cutoff_exact k (k + 9) hk (le_refl _) (by omega)).2 ⟨_, rfl, hs⟩
  omega

theorem thin_to_omissions_of_budget {m : ℕ}
    (hb : k + 1 + (commonNeighborCount n - (k + 1)) = commonNeighborCount n)
    (hm : m ≤ n.choose 2)
    (X : Finset (Edge n)) (hX : TripleFeasible X t (commonNeighborCount n - (k + 1)))
    (hc : n.choose 2 - m ≤ X.card) :
    ∃ Y : Finset (Edge n), Y.card = m ∧ OmissionFeasible Y t k := by
  obtain ⟨Z, hZX, hZcard⟩ := exists_subset_card_eq hc
  let Y := (univ : Finset (Edge n)) \ Z
  have hY : Y.card = m := by
    dsimp only [Y]
    rw [card_sdiff_of_subset (subset_univ _), card_all_pairs, hZcard]
    omega
  have hZ : univ \ Y = Z := by ext e; simp [Y]
  refine ⟨Y, hY, (tripleFeasible_compl_of_budget hb Y).mp ?_⟩
  rw [hZ]
  intro T hT ha
  exact (card_le_card (filter_subset_filter _ hZX)).trans
    (hX T hT (ha.trans (card_le_card (filter_subset_filter _ hZX))))

private theorem thin_to_omissions {m : ℕ} (hn : k + 7 ≤ n) (hm : m ≤ n.choose 2)
    (X : Finset (Edge n)) (hX : TripleFeasible X t (commonNeighborCount n - (k + 1)))
    (hc : n.choose 2 - m ≤ X.card) :
    ∃ Y : Finset (Edge n), Y.card = m ∧ OmissionFeasible Y t k :=
  thin_to_omissions_of_budget (budget hn) hm X hX hc

private theorem mutual_upper_aux (hk : 60 ≤ k) (hn : k + 7 ≤ n) (hn' : n ≤ k + 8)
    {X : Finset (Edge n)} (hX : TripleFeasible X 2 (commonNeighborCount n - (k + 1))) :
    X.card ≤ n.choose 2 - (n - 1) := by
  have hc := choose_ge_pred (n := n) (by omega)
  by_contra! h
  obtain ⟨Y, hY, hf⟩ := thin_to_omissions (m := n - 2) hn (by omega) X hX (by omega)
  exact forbidden_by_padding hk hn (by omega) (Or.inr rfl) Y (by omega)
    (meets_active_mutual (by omega) Y hY) hf

private theorem mutual_upper_seven (k : ℕ) (hk : 60 ≤ k) {X : Finset (Edge (k + 7))}
    (hX : MutualShortest X k) : X.card ≤ (k + 7).choose 2 - k - 6 := by
  have hu := mutual_upper_aux hk (by omega) (by omega) ((mutual_shortest_bridge X
    (budget (le_refl (k + 7)))).mp hX)
  omega

private theorem mutual_upper_eight (k : ℕ) (hk : 60 ≤ k) {X : Finset (Edge (k + 8))}
    (hX : MutualShortest X k) : X.card ≤ (k + 8).choose 2 - k - 7 := by
  have hu := mutual_upper_aux hk (by omega) (by omega) ((mutual_shortest_bridge X
    (budget (by omega : k + 7 ≤ k + 8))).mp hX)
  omega

private theorem outer_upper_seven (k : ℕ) (hk : 60 ≤ k) {X : Finset (Edge (k + 7))}
    (hX : OuterShortest X k) : X.card ≤ (k + 7).choose 2 - k - 7 := by
  have hF := (outer_shortest_bridge X (budget (le_refl (k + 7)))).mp hX
  have hc := choose_ge_pred (n := k + 7) (by omega)
  by_contra! h
  obtain ⟨Y, hY, hf⟩ := thin_to_omissions (m := k + 6) (le_refl (k + 7)) (by omega) X hF (by omega)
  exact forbidden_by_padding hk (le_refl (k + 7)) (by omega) (Or.inl rfl) Y hY.le
    (meets_active_outer (by omega) Y (by omega)) hf

private theorem outer_upper_eight (k : ℕ) (hk : 60 ≤ k) {X : Finset (Edge (k + 8))}
    (hX : OuterShortest X k) : X.card ≤ (k + 8).choose 2 - k - 7 :=
  mutual_upper_eight k hk (fun a b h => hX a b (Or.inl h.1))

private theorem residual_lower (Y : Finset (Edge n)) (T : Finset (Fin n)) :
    Y.card ≤ (residual Y T).card + ∑ v ∈ T, (Y.filter (fun e => v ∈ e.val)).card := by
  let I (v : Fin n) := Y.filter (fun e => v ∈ e.val)
  have ht : T.biUnion I = Y.filter (fun e => ¬ Disjoint e.val T) := by
    ext e
    simp only [I, mem_biUnion, mem_filter, Finset.not_disjoint_iff]
    tauto
  have hcount := card_filter_add_card_filter_not (s := Y) (fun e => Disjoint e.val T)
  have hmeet : (T.biUnion I).card ≤ ∑ v ∈ T, (I v).card := card_biUnion_le
  rw [ht] at hmeet
  exact hcount.symm.le.trans (Nat.add_le_add_left hmeet _)

theorem star_attains_omissions (v : Fin n) (hn : k + 5 ≤ n) :
    (graphOmissions (SimpleGraph.starGraph v)).card = n - 1 ∧
      OmissionFeasible (graphOmissions (SimpleGraph.starGraph v)) 2 k := by
  let Y := graphOmissions (SimpleGraph.starGraph v)
  have hY : Y.card = n - 1 := by
    dsimp only [Y]
    rw [star_omissions_eq, fan_card]
  refine ⟨hY, ?_⟩
  intro T hT ha
  have hv : v ∉ T := by
    intro hvT
    have hsub : pairs T \ Y ⊆ pairs (T.erase v) := by
      intro e he
      obtain ⟨heT, heY⟩ := mem_sdiff.mp he
      dsimp only [Y] at heY
      rw [star_omissions_eq] at heY
      have hv' : v ∉ e.val := by simpa using heY
      exact mem_pairs.mpr (fun u hu => mem_erase.mpr
        ⟨fun h => hv' (h ▸ hu), (mem_pairs.mp heT) hu⟩)
    have hcard := card_le_card hsub
    rw [card_pairs, card_erase_of_mem hvT, hT] at hcard
    have hsum := card_sdiff_add_card_inter (pairs T) Y
    rw [inter_comm (pairs T) Y, card_pairs, hT] at hsum
    change 2 + (Y ∩ pairs T).card ≤ 3 at ha
    have h3 : (3 : ℕ).choose 2 = 3 := rfl
    have h2 : ((3 : ℕ) - 1).choose 2 = 1 := rfl
    omega
  have hdeg (w : Fin n) (hw : w ∈ T) :
      (Y.filter (fun e => w ∈ e.val)).card = 1 :=
    (graphOmissions_degree (SimpleGraph.starGraph v) w).trans
      (SimpleGraph.degree_starGraph_of_ne_center (fun h => hv (h ▸ hw)))
  have hsum : (∑ w ∈ T, (Y.filter (fun e => w ∈ e.val)).card) = 3 := calc
    _ = ∑ _w ∈ T, 1 := sum_congr rfl hdeg
    _ = _ := by simp [hT]
  have hres := residual_lower Y T
  change k + 1 ≤ (residual Y T).card
  omega

private theorem star_attains (k : ℕ) (hk : 60 ≤ k) :
    ∃ X : Finset (Edge (k + 7)), X.card = (k + 7).choose 2 - k - 6 ∧ MutualShortest X k := by
  let v : Fin (k + 7) := ⟨0, by omega⟩
  let Y := graphOmissions (SimpleGraph.starGraph v)
  obtain ⟨hY, hF⟩ := star_attains_omissions (k := k) v (by omega)
  refine ⟨univ \ Y, ?_, (mutual_shortest_bridge _ (budget (le_refl (k + 7)))).mpr
    ((tripleFeasible_compl (le_refl (k + 7)) Y).mpr hF)⟩
  rw [card_sdiff_of_subset (subset_univ _), card_all_pairs, show Y.card = _ from hY]
  omega

private theorem degree_two_omission_feasible (Y : Finset (Edge n)) (hcard : k + 7 ≤ Y.card)
    (hdeg : ∀ v, (Y.filter (fun e => v ∈ e.val)).card ≤ 2) : OmissionFeasible Y t k := by
  intro T hT _
  have hsum : ∑ v ∈ T, (Y.filter (fun e => v ∈ e.val)).card ≤ 6 := calc
    _ ≤ ∑ _v ∈ T, 2 := sum_le_sum (fun v _ => hdeg v)
    _ = _ := by simp [hT]
  have hres := residual_lower Y T
  omega

private theorem cycle_attains (k : ℕ) :
    ∃ X : Finset (Edge (k + 7)), X.card = (k + 7).choose 2 - k - 7 ∧ OuterShortest X k := by
  let G := SimpleGraph.cycleGraph (k + 7)
  let Y := graphOmissions G
  have hdeg (v : Fin (k + 7)) : G.degree v = 2 :=
    SimpleGraph.cycleGraph_degree_three_le (n := k + 4) (v := v)
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hY : Y.card = k + 7 := by rw [graphOmissions_card]; omega
  refine ⟨univ \ Y, ?_, (outer_shortest_bridge _ (budget (le_refl (k + 7)))).mpr
    ((tripleFeasible_compl (le_refl (k + 7)) Y).mpr
      (degree_two_omission_feasible Y hY.ge
        (fun v => (graphOmissions_degree G v).le.trans (hdeg v).le)))⟩
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_finset_len, Fintype.card_fin,
    hY]
  omega

private theorem path_attains (k : ℕ) :
    ∃ X : Finset (Edge (k + 8)), X.card = (k + 8).choose 2 - k - 7 ∧ OuterShortest X k := by
  let G := SimpleGraph.pathGraph (k + 8)
  let Y := graphOmissions G
  have hdeg (v : Fin (k + 8)) : G.degree v ≤ 2 :=
    (G.degree_le_of_le (v := v) SimpleGraph.pathGraph_le_cycleGraph).trans
      (SimpleGraph.cycleGraph_degree_three_le (n := k + 5) (v := v)).le
  have hcount := (SimpleGraph.isTree_pathGraph_add_one (k + 7)).card_edgeFinset
  have hY : Y.card = k + 7 := by
    rw [graphOmissions_card]
    change G.edgeFinset.card + 1 = Fintype.card (Fin (k + 8)) at hcount
    simp only [Fintype.card_fin] at hcount
    omega
  refine ⟨univ \ Y, ?_, (outer_shortest_bridge _ (budget (by omega : k + 7 ≤ k + 8))).mpr
    ((tripleFeasible_compl (by omega : k + 7 ≤ k + 8) Y).mpr
      (degree_two_omission_feasible Y hY.ge
        (fun v => (graphOmissions_degree G v).le.trans (hdeg v))))⟩
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_finset_len, Fintype.card_fin,
    hY]
  omega

/-- The exact mutual maximum at order `k + 7`, attained by omitting a full star. -/
theorem mutual_seven_exact (k : ℕ) (hk : 60 ≤ k) :
    IsGreatest {q : ℕ | ∃ X : Finset (Edge (k + 7)), X.card = q ∧ MutualShortest X k}
      ((k + 7).choose 2 - k - 6) :=
  ⟨star_attains k hk, by rintro _ ⟨X, rfl, hX⟩; exact mutual_upper_seven k hk hX⟩

/-- The exact outer maximum at order `k + 7`, attained by omitting a spanning cycle. -/
theorem outer_seven_exact (k : ℕ) (hk : 60 ≤ k) :
    IsGreatest {q : ℕ | ∃ X : Finset (Edge (k + 7)), X.card = q ∧ OuterShortest X k}
      ((k + 7).choose 2 - k - 7) :=
  ⟨cycle_attains k, by rintro _ ⟨X, rfl, hX⟩; exact outer_upper_seven k hk hX⟩

/-- The exact mutual maximum at order `k + 8`, attained by omitting a spanning path. -/
theorem mutual_eight_exact (k : ℕ) (hk : 60 ≤ k) :
    IsGreatest {q : ℕ | ∃ X : Finset (Edge (k + 8)), X.card = q ∧ MutualShortest X k}
      ((k + 8).choose 2 - k - 7) := by
  obtain ⟨X, hcard, hX⟩ := path_attains k
  exact ⟨⟨X, hcard, fun a b h => hX a b (Or.inl h.1)⟩,
    by rintro _ ⟨X, rfl, hX⟩; exact mutual_upper_eight k hk hX⟩

/-- The exact outer maximum at order `k + 8`, attained by omitting a spanning path. -/
theorem outer_eight_exact (k : ℕ) (hk : 60 ≤ k) :
    IsGreatest {q : ℕ | ∃ X : Finset (Edge (k + 8)), X.card = q ∧ OuterShortest X k}
      ((k + 8).choose 2 - k - 7) :=
  ⟨path_attains k, by rintro _ ⟨X, rfl, hX⟩; exact outer_upper_eight k hk hX⟩

end
end D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
