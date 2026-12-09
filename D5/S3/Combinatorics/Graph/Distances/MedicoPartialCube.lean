/- GID: D5/S3/Combinatorics/Graph/Distances/MedicoPartialCube
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/MedicoPartialCube
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Copy]
   utility: none
   digest: Finite connected induced-K₂,₃-free graphs with a medico vertex embed isometrically in a Boolean hypercube. -/

import D5.S3.Combinatorics.Graph.Distances.MedicoConvexSubgraph
import D5.S3.Combinatorics.Graph.Hypercube
import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Medico vertices and partial cubes

The proof labels vertices in order of distance from the medico vertex. A vertex
with one predecessor receives a fresh coordinate. With multiple predecessors,
the union of two predecessor labels determines its label, and the induced
K₂,₃ exclusion forces every predecessor label to be a one-coordinate deletion.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped symmDiff

namespace D5.S3.Combinatorics.Graph.Distances.MedicoPartialCube

open SimpleGraph
open D5.S3.Combinatorics.Graph.Distances.MedicoConvexSubgraph
open D5.S3.Combinatorics.Graph.Hypercube

variable {V : Type*} {G : SimpleGraph V}

private theorem exists_rooted_median {μ : V} (hμ : Medico G μ) (x p : V) :
    ∃ m, Median G μ x p m := by
  classical
  by_cases hμx : μ = x
  · subst x
    exact ⟨μ, by simp [Median, Between]⟩
  by_cases hμp : μ = p
  · subst p
    exact ⟨μ, by simp [Median, Between]⟩
  by_cases hxp : x = p
  · subst p
    exact ⟨x, by simp [Median, Between]⟩
  obtain ⟨m, hm, _⟩ := hμ hμx hμp hxp
  exact ⟨m, hm⟩

/-- A neighbor one step closer to the root. -/
private def RootedPredecessor (G : SimpleGraph V) (μ v p : V) : Prop :=
  G.Adj v p ∧ G.dist μ p + 1 = G.dist μ v

/-- A shortest route to a vertex of no greater rank starts with a rooted predecessor. -/
private theorem exists_rooted_predecessor_on_geodesic {μ v x : V}
    (hconn : G.Connected) (hμ : Medico G μ)
    (hrank : G.dist μ x ≤ G.dist μ v) (hxv : x ≠ v) :
    ∃ p : V, RootedPredecessor G μ v p ∧
      G.dist v x = 1 + G.dist p x ∧
      ∀ q : V, RootedPredecessor G μ v q → G.dist v x ≤ 1 + G.dist q x := by
  have route_bound (q : V) (hq : G.Adj v q) : G.dist v x ≤ 1 + G.dist q x := by
    simpa only [dist_eq_one_iff_adj.mpr hq] using
      (hconn.dist_triangle (u := v) (v := q) (w := x))
  obtain ⟨z, hz⟩ := exists_rooted_median hμ v x
  have hroot : G.dist μ z + G.dist z v = G.dist μ v := hz.1
  have htoX : G.dist μ z + G.dist z x = G.dist μ x := hz.2.1
  have hvx : G.dist v z + G.dist z x = G.dist v x := hz.2.2
  have hzv : z ≠ v := by
    intro h
    subst z
    exact hxv ((hconn.dist_eq_zero_iff (u := v) (v := x)).mp (by omega)).symm
  obtain ⟨s, hs⟩ := hconn.exists_walk_length_eq_dist v z
  have hs_nil : ¬ s.Nil := fun h => hzv h.eq.symm
  let p := s.snd
  have hp : G.Adj v p := s.adj_snd hs_nil
  have htail : s.tail.length + 1 = G.dist v z := by
    rw [s.length_tail_add_one hs_nil, hs]
  have hpz : G.dist p z ≤ s.tail.length := G.dist_le s.tail
  have hzvDist : G.dist z v = G.dist v z := dist_comm
  have hzpDist : G.dist z p = G.dist p z := dist_comm
  have hμp := hconn.dist_triangle (u := μ) (v := z) (w := p)
  have hμv := hconn.dist_triangle (u := μ) (v := p) (w := v)
  rw [dist_eq_one_iff_adj.mpr hp.symm] at hμv
  have hpx := hconn.dist_triangle (u := p) (v := z) (w := x)
  have hvpx := route_bound p hp
  exact ⟨p, ⟨hp, by omega⟩, by omega, fun q hq => route_bound q hq.1⟩

private theorem same_rank_nonadj_of_medico {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {μ : V} (hμ : Medico G μ) ⦃x y : V⦄
    (hrank : G.dist μ x = G.dist μ y) : ¬ G.Adj x y := by
  intro hadj
  have hμx : μ ≠ x := by
    intro heq
    subst x
    exact hadj.ne (hconn.dist_eq_zero_iff.mp (by simpa using hrank.symm))
  have hμy : μ ≠ y := by
    intro heq
    subst y
    exact hadj.ne' (hconn.dist_eq_zero_iff.mp (by simpa using hrank))
  obtain ⟨m, hm, _⟩ := hμ hμx hμy hadj.ne
  have hx : G.dist μ m + G.dist m x = G.dist μ x := hm.1
  have hy : G.dist μ m + G.dist m y = G.dist μ y := hm.2.1
  have hxy : G.dist m x + G.dist m y = 1 := by
    rw [dist_comm (u := m) (v := x)]
    exact hm.2.2.trans (dist_eq_one_iff_adj.mpr hadj)
  omega

/-- Two distinct nonadjacent vertices with three distinct, pairwise nonadjacent common
neighbors give an induced copy of `K₂,₃`. -/
private theorem isIndContained_k23_of_commonNeighbors {V : Type*} {G : SimpleGraph V}
    {u v a b c : V}
    (huv : u ≠ v) (huvNonadj : ¬ G.Adj u v)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (habNonadj : ¬ G.Adj a b) (hacNonadj : ¬ G.Adj a c) (hbcNonadj : ¬ G.Adj b c)
    (hua : G.Adj u a) (hub : G.Adj u b) (huc : G.Adj u c)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsIndContained G := by
  let vertex : Fin 2 ⊕ Fin 3 → V :=
    Sum.elim (Fin.cases u (fun _ ↦ v)) (Fin.cases a (Fin.cases b (fun _ ↦ c)))
  have vertex_injective : Function.Injective vertex := by
    simp [Function.Injective, Sum.forall, Fin.forall_fin_succ, vertex,
      huv, huv.symm, hab, hab.symm, hac, hac.symm, hbc, hbc.symm,
      hua.ne, hua.ne', hub.ne, hub.ne', huc.ne, huc.ne',
      hva.ne, hva.ne', hvb.ne, hvb.ne', hvc.ne, hvc.ne']
  have vertex_adj_iff : ∀ x y, G.Adj (vertex x) (vertex y) ↔
      (completeBipartiteGraph (Fin 2) (Fin 3)).Adj x y := by
    simp [Sum.forall, Fin.forall_fin_succ, vertex, completeBipartiteGraph_adj,
      huvNonadj, mt SimpleGraph.Adj.symm huvNonadj,
      habNonadj, mt SimpleGraph.Adj.symm habNonadj,
      hacNonadj, mt SimpleGraph.Adj.symm hacNonadj,
      hbcNonadj, mt SimpleGraph.Adj.symm hbcNonadj,
      hua, hua.symm, hub, hub.symm, huc, huc.symm, hva, hva.symm, hvb, hvb.symm, hvc, hvc.symm]
  exact ⟨{
    toFun := vertex
    inj' := vertex_injective
    map_rel_iff' := fun {x y} ↦ vertex_adj_iff x y }⟩

variable {α : Type*} [DecidableEq α]

/-- An element of both labels missing from `T` determines `T` under the cardinality hypotheses. -/
private theorem exists_eq_erase_union_of_card_sdiff_eq_one {A B T : Finset α}
    (hBA : (B \ A).card = 1)
    (hTCard : T.card = A.card) (hAT : (A \ T).card = 1) (hBT : (B \ T).card = 1)
    (hMissing : ¬ A ∩ B ⊆ T) :
    ∃ c ∈ A ∩ B, T = (A ∪ B).erase c := by
  obtain ⟨c, hcAB, hcT⟩ := Finset.not_subset.mp hMissing
  obtain ⟨hcA, hcB⟩ := Finset.mem_inter.mp hcAB
  have onlyMissing {S : Finset α} (hcS : c ∈ S) (hST : (S \ T).card = 1)
      {x : α} (hxS : x ∈ S) (hxT : x ∉ T) : x = c := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hST
    have hc : c ∈ S \ T := Finset.mem_sdiff.mpr ⟨hcS, hcT⟩
    have hx : x ∈ S \ T := Finset.mem_sdiff.mpr ⟨hxS, hxT⟩
    rw [ha, Finset.mem_singleton] at hc hx
    exact hx.trans hc.symm
  have hSubset : (A ∪ B).erase c ⊆ T := by
    intro x hx
    obtain ⟨hxc, hxAB⟩ := Finset.mem_erase.mp hx
    by_contra hxT
    rcases Finset.mem_union.mp hxAB with hxA | hxB
    · exact hxc (onlyMissing hcA hAT hxA hxT)
    · exact hxc (onlyMissing hcB hBT hxB hxT)
  have hUnion : (A ∪ B).card = A.card + 1 := by
    simpa [hBA, Finset.union_comm, Nat.add_comm] using (Finset.card_sdiff_add_card B A).symm
  have hErase := Finset.card_erase_add_one
    (Finset.mem_union.mpr (Or.inl hcA) : c ∈ A ∪ B)
  refine ⟨c, hcAB, (Finset.eq_of_subset_of_card_le hSubset ?_).symm⟩
  omega

/-- The extra distance through `U.erase i` is two exactly when `i` belongs to `X`. -/
private theorem one_add_card_symmDiff_erase {X U : Finset α} {i : α} (hiU : i ∈ U) :
    1 + (X ∆ U.erase i).card = if i ∈ X then (X ∆ U).card + 2 else (X ∆ U).card := by
  by_cases hiX : i ∈ X
  · have hiDiff : i ∉ X ∆ U := by simp [Finset.mem_symmDiff, hiX, hiU]
    have hDiff : X ∆ U.erase i = insert i (X ∆ U) := by
      ext x
      by_cases hxi : x = i
      · subst x
        simp [Finset.mem_symmDiff, hiX]
      · simp [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_erase, hxi]
    rw [ite_eq_left hiX, hDiff, Finset.card_insert_of_notMem hiDiff]
    omega
  · have hiDiff : i ∈ X ∆ U := Finset.mem_symmDiff.mpr (Or.inr ⟨hiU, hiX⟩)
    have hDiff : X ∆ U.erase i = (X ∆ U).erase i := by
      ext x
      by_cases hxi : x = i
      · subst x
        simp [Finset.mem_symmDiff, hiX]
      · simp [Finset.mem_symmDiff, Finset.mem_erase, hxi]
    rw [ite_eq_right hiX, hDiff, Nat.add_comm 1]
    exact Finset.card_erase_add_one hiDiff

/-- A retained coordinate distinguishes the two predecessor intersections. -/
private theorem inter_erase_ne_of_ne {X U : Finset α} {i j : α}
    (hi : i ∈ X ∩ U) (hij : i ≠ j) :
    X ∩ U.erase i ≠ X ∩ U.erase j := by
  obtain ⟨hiX, hiU⟩ := Finset.mem_inter.mp hi
  have hRight : i ∈ X ∩ U.erase j :=
    Finset.mem_inter.mpr ⟨hiX, Finset.mem_erase.mpr ⟨hij, hiU⟩⟩
  intro h
  have hLeft : i ∈ X ∩ U.erase i := h ▸ hRight
  exact (Finset.mem_erase.mp (Finset.mem_inter.mp hLeft).2).1 rfl

private theorem card_symmDiff_eq_card_sdiff_add (A B : Finset α) :
    (A ∆ B).card = (A \ B).card + (B \ A).card := by
  rw [Finset.symmDiff_def]
  exact Finset.card_union_of_disjoint (Finset.sdiff_disjoint.mono_right Finset.sdiff_subset)

private theorem subset_of_card_add_card_symmDiff_eq {A B : Finset α}
    (h : A.card + (A ∆ B).card = B.card) : A ⊆ B := by
  rw [card_symmDiff_eq_card_sdiff_add] at h
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hB
  have hEmpty : (A \ B).card = 0 := by omega
  exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hEmpty)

/-- The three distance equalities for the labels of a median with the empty set
force its label to be the intersection. -/
private theorem eq_inter_of_card_symmDiff {S T M : Finset α}
    (hMS : M.card + (M ∆ S).card = S.card)
    (hMT : M.card + (M ∆ T).card = T.card)
    (hSMT : (S ∆ M).card + (M ∆ T).card = (S ∆ T).card) :
    M = S ∩ T := by
  have hSubS := subset_of_card_add_card_symmDiff_eq hMS
  have hSubT := subset_of_card_add_card_symmDiff_eq hMT
  have hDistST := card_symmDiff_eq_card_sdiff_add S T
  have hPartsS := Finset.card_sdiff_add_card_inter S T
  have hPartsT := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm T S] at hPartsT
  rw [symmDiff_comm S M] at hSMT
  exact Finset.eq_of_subset_of_card_le (Finset.subset_inter hSubS hSubT) (by omega)

/-- Equal-sized labels at symmetric-difference distance two each have one exclusive element. -/
private theorem card_sdiff_eq_one_of_card_eq_of_card_symmDiff_eq_two {S T : Finset α}
    (hCard : S.card = T.card) (hDist : (S ∆ T).card = 2) :
    (S \ T).card = 1 ∧ (T \ S).card = 1 := by
  have hEqual := Finset.card_sdiff_eq_card_sdiff_iff.mpr hCard
  rw [card_symmDiff_eq_card_sdiff_add] at hDist
  exact ⟨by omega, by omega⟩

private theorem exists_mem_erase_union_of_card_sdiff_eq_one {A B : Finset α}
    (h : (B \ A).card = 1) : ∃ i ∈ A ∪ B, A = (A ∪ B).erase i := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  have hiB : i ∈ B := (Finset.mem_sdiff.mp (hi.symm ▸ Finset.mem_singleton_self i)).1
  refine ⟨i, Finset.mem_union.mpr (Or.inr hiB), ?_⟩
  calc
    A = (A ∪ B) \ ((A ∪ B) \ A) :=
      (Finset.sdiff_sdiff_eq_self Finset.subset_union_left).symm
    _ = (A ∪ B).erase i := by
      rw [Finset.union_sdiff_left, hi, Finset.sdiff_singleton_eq_erase]

/-- Every predecessor label is obtained from the union of two distinct predecessor
labels by deleting one coordinate. -/
private theorem predecessor_label_eq_erase_union
    (hconn : G.Connected) {μ v : V} (hμ : Medico G μ)
    (hNoK23 : ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsIndContained G)
    {S : Finset V} (hroot : μ ∈ S)
    (hbelow : ∀ y, G.dist μ y < G.dist μ v → y ∈ S)
    {F : V → Finset α} (hrootLabel : F μ = ∅)
    (hmetric : ∀ x ∈ S, ∀ y ∈ S, G.dist x y = (F x ∆ F y).card)
    {a b : V} (ha : RootedPredecessor G μ v a) (hb : RootedPredecessor G μ v b)
    (hab : a ≠ b) :
    ∀ p, RootedPredecessor G μ v p → ∃ i ∈ F a ∪ F b, F p = (F a ∪ F b).erase i := by
  have pred_mem {x : V} (hx : RootedPredecessor G μ v x) : x ∈ S :=
    hbelow x (Nat.lt_of_succ_le (le_of_eq hx.2))
  have root_dist {x : V} (hx : x ∈ S) : G.dist μ x = (F x).card := by
    rw [hmetric μ hroot x hx, hrootLabel]
    change (⊥ ∆ F x).card = (F x).card
    rw [bot_symmDiff]
  have same_rank {x y : V} (hx : RootedPredecessor G μ v x)
      (hy : RootedPredecessor G μ v y) : G.dist μ x = G.dist μ y := by
    have hxRank := hx.2
    have hyRank := hy.2
    omega
  have root_ne {x y : V} (hxy : x ≠ y) (hrank : G.dist μ x = G.dist μ y) : μ ≠ x := by
    intro hμx
    have hyZero : G.dist μ y = 0 := by rw [← hrank, ← hμx, dist_self]
    exact hxy (hμx.symm.trans (hconn.dist_eq_zero_iff.mp hyZero))
  have pred_nonadj {x y : V} (hx : RootedPredecessor G μ v x)
      (hy : RootedPredecessor G μ v y) : ¬ G.Adj x y :=
    same_rank_nonadj_of_medico hconn hμ (same_rank hx hy)
  have pred_dist {x y : V} (hx : RootedPredecessor G μ v x)
      (hy : RootedPredecessor G μ v y) (hxy : x ≠ y) : G.dist x y = 2 := by
    have hlo := hconn.one_lt_dist_of_ne_of_not_adj hxy (pred_nonadj hx hy)
    have hhi := hconn.dist_triangle (u := x) (v := v) (w := y)
    rw [dist_eq_one_iff_adj.mpr hx.1.symm, dist_eq_one_iff_adj.mpr hy.1] at hhi
    omega
  have pred_sdiff {x y : V} (hx : RootedPredecessor G μ v x)
      (hy : RootedPredecessor G μ v y) (hxy : x ≠ y) :
      ((F x) \ (F y)).card = 1 ∧ ((F y) \ (F x)).card = 1 := by
    apply card_sdiff_eq_one_of_card_eq_of_card_symmDiff_eq_two
    · rw [← root_dist (pred_mem hx), ← root_dist (pred_mem hy)]
      exact same_rank hx hy
    · rw [← hmetric x (pred_mem hx) y (pred_mem hy)]
      exact pred_dist hx hy hxy
  obtain ⟨hAB, hBA⟩ := pred_sdiff ha hb hab
  intro p hp
  by_cases hap : a = p
  · subst p
    exact exists_mem_erase_union_of_card_sdiff_eq_one hBA
  by_cases hbp : b = p
  · subst p
    simpa only [Finset.union_comm (F b) (F a)] using
      (exists_mem_erase_union_of_card_sdiff_eq_one hAB)
  have habRank := same_rank ha hb
  obtain ⟨m, hm, _⟩ := hμ (root_ne hab habRank) (root_ne hab.symm habRank.symm) hab
  have hma : G.dist μ m + G.dist m a = G.dist μ a := hm.1
  have hmb : G.dist μ m + G.dist m b = G.dist μ b := hm.2.1
  have hamb : G.dist a m + G.dist m b = 2 := hm.2.2.trans (pred_dist ha hb hab)
  rw [dist_comm (u := a) (v := m)] at hamb
  have hmaOne : G.dist m a = 1 := by omega
  have hmbOne : G.dist m b = 1 := by omega
  have hmRank : G.dist μ m + 2 = G.dist μ v := by
    have haRank := ha.2
    omega
  have hmMem : m ∈ S := hbelow m (by omega)
  have hmLabel : F m = F a ∩ F b := by
    apply eq_inter_of_card_symmDiff
    · simpa only [Between, root_dist hmMem, root_dist (pred_mem ha),
        hmetric m hmMem a (pred_mem ha)] using hm.1
    · simpa only [Between, root_dist hmMem, root_dist (pred_mem hb),
        hmetric m hmMem b (pred_mem hb)] using hm.2.1
    · simpa only [Between, hmetric a (pred_mem ha) m hmMem,
        hmetric m hmMem b (pred_mem hb), hmetric a (pred_mem ha) b (pred_mem hb)] using hm.2.2
  have hMissing : ¬ F a ∩ F b ⊆ F p := by
    intro hOverlap
    have hSub : F m ⊆ F p := hmLabel.symm ▸ hOverlap
    have hmpOne : G.dist m p = 1 := by
      rw [hmetric m hmMem p (pred_mem hp), symmDiff_of_le hSub]
      have hCard := Finset.card_sdiff_add_card_eq_card hSub
      rw [← root_dist hmMem, ← root_dist (pred_mem hp)] at hCard
      have hpRank := hp.2
      omega
    have hvm : v ≠ m := by
      intro h
      rw [h] at hmRank
      omega
    have hvmNonadj : ¬ G.Adj v m := by
      intro h
      have htri := hconn.dist_triangle (u := μ) (v := m) (w := v)
      rw [dist_eq_one_iff_adj.mpr h.symm] at htri
      omega
    exact hNoK23 (isIndContained_k23_of_commonNeighbors hvm hvmNonadj hab hap hbp
      (pred_nonadj ha hb) (pred_nonadj ha hp) (pred_nonadj hb hp) ha.1 hb.1 hp.1
      (dist_eq_one_iff_adj.mp hmaOne) (dist_eq_one_iff_adj.mp hmbOne)
      (dist_eq_one_iff_adj.mp hmpOne))
  have hpCard : (F p).card = (F a).card := by
    rw [← root_dist (pred_mem hp), ← root_dist (pred_mem ha)]
    exact same_rank hp ha
  obtain ⟨i, hi, hErase⟩ := exists_eq_erase_union_of_card_sdiff_eq_one hBA
    hpCard (pred_sdiff ha hp hap).1 (pred_sdiff hb hp hbp).1 hMissing
  obtain ⟨hiA, _⟩ := Finset.mem_inter.mp hi
  exact ⟨i, Finset.mem_union.mpr (Or.inl hiA), hErase⟩

private theorem between_of_geodesic_extension (hconn : G.Connected) {a m p b : V}
    (ham : Between G a m p) (hap : Between G a p b) : Between G a m b := by
  unfold Between at *
  have hab := hconn.dist_triangle (u := a) (v := m) (w := b)
  have hmb := hconn.dist_triangle (u := m) (v := p) (w := b)
  omega

/-- With two distinct predecessors and deletion labels, an old vertex has a
shortest route through a predecessor whose deleted coordinate it lacks. -/
private theorem dist_eq_card_symmDiff_of_multiple_predecessors [DecidableEq V]
    (hconn : G.Connected) {μ v : V} (hμ : Medico G μ)
    {S : Finset V} (hroot : μ ∈ S) (hv : v ∉ S)
    (hbelow : ∀ y, G.dist μ y < G.dist μ v → y ∈ S)
    {F : V → Finset α} (hrootLabel : F μ = ∅)
    (hmetric : ∀ x ∈ S, ∀ y ∈ S, G.dist x y = (F x ∆ F y).card)
    {U : Finset α}
    (hdelete : ∀ p, RootedPredecessor G μ v p → ∃ i ∈ U, F p = U.erase i)
    {p q : V} (hp : RootedPredecessor G μ v p) (hq : RootedPredecessor G μ v q)
    (hpq : p ≠ q) {x : V} (hx : x ∈ S)
    (hxRank : G.dist μ x ≤ G.dist μ v) :
    G.dist v x = (F x ∆ U).card := by
  classical
  choose i hiU herase using hdelete
  have pred_mem (r : V) (hr : RootedPredecessor G μ v r) : r ∈ S := by
    exact hbelow r (Nat.lt_of_succ_le (le_of_eq hr.2))
  have root_dist (y : V) (hy : y ∈ S) : G.dist μ y = (F y).card := by
    rw [hmetric μ hroot y hy, hrootLabel]
    change (⊥ ∆ F y).card = (F y).card
    rw [bot_symmDiff]
  have route (r : V) (hr : RootedPredecessor G μ v r) :
      1 + G.dist r x =
        if i r hr ∈ F x then (F x ∆ U).card + 2 else (F x ∆ U).card := by
    rw [hmetric r (pred_mem r hr) x hx, symmDiff_comm (F r) (F x), herase r hr]
    exact one_add_card_symmDiff_erase (hiU r hr)
  have hxv : x ≠ v := fun heq => hv (heq ▸ hx)
  obtain ⟨r₀, hr₀, hshort, hbound⟩ := exists_rooted_predecessor_on_geodesic hconn hμ hxRank hxv
  have hmissing : ∃ r, ∃ hr : RootedPredecessor G μ v r, i r hr ∉ F x := by
    by_contra! hall
    -- All predecessor routes have the same length in this case.
    have geodesic (r : V) (hr : RootedPredecessor G μ v r) :
        G.dist v x = 1 + G.dist r x := by
      calc
        G.dist v x = 1 + G.dist r₀ x := hshort
        _ = (F x ∆ U).card + 2 := (route r₀ hr₀).trans (ite_eq_left (hall r₀ hr₀))
        _ = 1 + G.dist r x := ((route r hr).trans (ite_eq_left (hall r hr))).symm
    have transported (r : V) (hr : RootedPredecessor G μ v r) :
        ∃ m, Median G μ x v m ∧ F m = F x ∩ U.erase (i r hr) := by
      obtain ⟨m, hm⟩ := exists_rooted_median hμ x r
      have hm_mem : m ∈ S := by
        apply hbelow
        have hmr : G.dist μ m + G.dist m r = G.dist μ r := hm.2.1
        have hrank := hr.2
        omega
      have hmLabel : F m = F x ∩ F r := by
        apply eq_inter_of_card_symmDiff
        · simpa only [Between, root_dist m hm_mem, root_dist x hx, hmetric m hm_mem x hx]
            using hm.1
        · simpa only [Between, root_dist m hm_mem, root_dist r (pred_mem r hr),
            hmetric m hm_mem r (pred_mem r hr)] using hm.2.1
        · simpa only [Between, hmetric x hx m hm_mem, hmetric m hm_mem r (pred_mem r hr),
            hmetric x hx r (pred_mem r hr)] using hm.2.2
      have hrv : G.dist r v = 1 := dist_eq_one_iff_adj.mpr hr.1.symm
      have hrootVia : Between G μ r v := by
        simpa only [Between, hrv] using hr.2
      have hxVia : Between G x r v := by
        simpa only [Between, hrv, dist_comm (u := x) (v := r), dist_comm (u := x) (v := v),
          Nat.add_comm] using (geodesic r hr).symm
      exact ⟨m, ⟨hm.1, between_of_geodesic_extension hconn hm.2.1 hrootVia,
        between_of_geodesic_extension hconn hm.2.2 hxVia⟩, by simpa only [herase r hr] using hmLabel⟩
    have hμx : μ ≠ x := by
      intro heq
      have hi := hall p hp
      exact Finset.notMem_empty _ (by simpa only [← heq, hrootLabel] using hi)
    have hμv : μ ≠ v := fun heq => hv (heq ▸ hroot)
    obtain ⟨m, _, huniq⟩ := hμ hμx hμv hxv
    obtain ⟨mp, hmp, hmpLabel⟩ := transported p hp
    obtain ⟨mq, hmq, hmqLabel⟩ := transported q hq
    have hij : i p hp ≠ i q hq := by
      intro hij
      have hlabels : F p = F q := by rw [herase p hp, herase q hq, hij]
      apply hpq
      apply (hconn.dist_eq_zero_iff (u := p) (v := q)).mp
      rw [hmetric p (pred_mem p hp) q (pred_mem q hq), hlabels, symmDiff_self]
      rfl
    have hinter := inter_erase_ne_of_ne (Finset.mem_inter.mpr ⟨hall p hp, hiU p hp⟩) hij
    apply hinter
    rw [← hmpLabel, ← hmqLabel, huniq mp hmp, huniq mq hmq]
  obtain ⟨r, hr, hir⟩ := hmissing
  have hle := hbound r hr
  rw [route r hr, ite_eq_right hir] at hle
  rw [route r₀ hr₀] at hshort
  split at hshort <;> omega

/-- Assigning a label with the required distances extends the metric on the old vertices. -/
private theorem extend_labels [DecidableEq V] {v : V} {S : Finset V} (hv : v ∉ S)
    {F : V → Finset α} {U : Finset α}
    (hmetric : ∀ x ∈ S, ∀ y ∈ S, G.dist x y = (F x ∆ F y).card)
    (hdist : ∀ x ∈ S, G.dist v x = (U ∆ F x).card) :
    ∃ F' : V → Finset α, (∀ x ∈ S, F' x = F x) ∧
      ∀ x ∈ insert v S, ∀ y ∈ insert v S, G.dist x y = (F' x ∆ F' y).card := by
  let F' (x : V) := if x = v then U else F x
  have hnew : F' v = U := ite_eq_left rfl
  have hagree (x : V) (hx : x ∈ S) : F' x = F x :=
    ite_eq_right (fun heq : x = v => hv (heq ▸ hx))
  refine ⟨F', hagree, ?_⟩
  intro x hx y hy
  rcases Finset.mem_insert.mp hx with rfl | hxold
  · rcases Finset.mem_insert.mp hy with rfl | hyold
    · simp
    · rw [hnew, hagree y hyold]
      exact hdist y hyold
  · rcases Finset.mem_insert.mp hy with rfl | hyold
    · rw [dist_comm, symmDiff_comm, hnew, hagree x hxold]
      exact hdist x hxold
    · rw [hagree x hxold, hagree y hyold]
      exact hmetric x hxold y hyold

/-- If every rooted predecessor of `v` is the old vertex `a`, extend the labels
by assigning `v` the label of `a` with one fresh coordinate. -/
private theorem exists_label_extension_of_single_predecessor {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {μ v a : V} (hμ : Medico G μ)
    {S : Finset V} (hv : v ∉ S) (ha : a ∈ S)
    (hbefore : ∀ x ∈ S, G.dist μ x ≤ G.dist μ v)
    (hunique : ∀ p, RootedPredecessor G μ v p → p = a)
    {F : V → Finset ℕ}
    (hmetric : ∀ x ∈ S, ∀ y ∈ S, G.dist x y = (F x ∆ F y).card) :
    ∃ F' : V → Finset ℕ, (∀ x ∈ S, F' x = F x) ∧
      ∀ x ∈ insert v S, ∀ y ∈ insert v S, G.dist x y = (F' x ∆ F' y).card := by
  obtain ⟨fresh, hfresh⟩ := (S.biUnion F).exists_notMem
  have hfreshOld (x : V) (hx : x ∈ S) : fresh ∉ F x :=
    fun h => hfresh (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)
  apply extend_labels hv hmetric (U := insert fresh (F a))
  intro x hx
  have hxv : x ≠ v := fun h => hv (h ▸ hx)

  obtain ⟨p, hp, hroute, _⟩ :=
    exists_rooted_predecessor_on_geodesic hconn hμ (hbefore x hx) hxv
  rw [hunique p hp] at hroute
  have hdiff : insert fresh (F a) ∆ F x = insert fresh (F a ∆ F x) := by
    simp only [Finset.symmDiff_def, Finset.insert_sdiff_of_notMem _ (hfreshOld x hx),
      Finset.sdiff_insert_of_notMem (hfreshOld x hx), Finset.insert_union]
  have hfreshDiff : fresh ∉ F a ∆ F x := by
    simp [Finset.mem_symmDiff, hfreshOld a ha, hfreshOld x hx]
  rw [hroute, hmetric a ha x hx, hdiff, Finset.card_insert_of_notMem hfreshDiff, Nat.add_comm 1]

/-- Exact labels extend from the root to all vertices if they can be extended at each
insertion in nondecreasing rank. The step allows old vertices of the same rank. -/
private theorem exists_finset_label_of_rank_extension {V : Type*} [Fintype V] [DecidableEq V]
    (r : V → ℕ) (μ : V) (d : V → V → ℕ)
    (hzero : ∀ x, r x = 0 ↔ x = μ) (hself : d μ μ = 0)
    (extend : ∀ (S : Finset V) (v : V), μ ∈ S → v ∉ S → 0 < r v →
      (∀ x ∈ S, r x ≤ r v) → (∀ x, r x < r v → x ∈ S) →
      ∀ label : V → Finset ℕ, label μ = ∅ →
        (∀ x ∈ S, ∀ y ∈ S, d x y = (label x ∆ label y).card) →
        ∃ label' : V → Finset ℕ, (∀ x ∈ S, label' x = label x) ∧
          ∀ x ∈ insert v S, ∀ y ∈ insert v S, d x y = (label' x ∆ label' y).card) :
    ∃ label : V → Finset ℕ, label μ = ∅ ∧
      ∀ x y, d x y = (label x ∆ label y).card := by
  have finish (n : ℕ) : ∀ (S : Finset V), (Finset.univ \ S).card = n → μ ∈ S →
      (∀ x ∈ S, ∀ y ∉ S, r x ≤ r y) →
      ∀ label : V → Finset ℕ, label μ = ∅ →
        (∀ x ∈ S, ∀ y ∈ S, d x y = (label x ∆ label y).card) →
        ∃ label : V → Finset ℕ, label μ = ∅ ∧
          ∀ x y, d x y = (label x ∆ label y).card := by
    refine Nat.strong_induction_on n ?_
    intro k ih S hcard hroot hrank label hrootLabel hexact
    by_cases hremaining : (Finset.univ \ S).Nonempty
    · obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image (Finset.univ \ S) r hremaining
      have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
      have hvpos : 0 < r v := Nat.pos_of_ne_zero fun hvzero =>
        hvS (((hzero v).mp hvzero).symm ▸ hroot)
      have hle (x : V) (hx : x ∈ S) : r x ≤ r v := hrank x hx v hvS
      have hlt (x : V) (hx : r x < r v) : x ∈ S := by
        by_contra hxS
        exact (not_lt_of_ge (hmin x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩))) hx
      obtain ⟨label', hagree, hexact'⟩ := extend S v hroot hvS hvpos hle hlt label hrootLabel hexact
      have hdecrease : (Finset.univ \ insert v S).card < k := by
        rw [Finset.sdiff_insert, ← hcard]
        exact Finset.card_erase_lt_of_mem hv
      have hrank' : ∀ x ∈ insert v S, ∀ y ∉ insert v S, r x ≤ r y := by
        intro x hx y hy
        have hyS : y ∉ S := fun hyMem => hy (Finset.mem_insert_of_mem hyMem)
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact hmin y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyS⟩)
        · exact hrank x hxS y hyS
      exact ih _ hdecrease (insert v S) rfl (Finset.mem_insert_of_mem hroot) hrank'
        label' ((hagree μ hroot).trans hrootLabel) hexact'
    · have hmem (x : V) : x ∈ S := by
        by_contra hx
        exact hremaining ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
      exact ⟨label, hrootLabel, fun x y => hexact x (hmem x) y (hmem y)⟩
  refine finish _ {μ} rfl (Finset.mem_singleton_self μ) ?_ (fun _ => ∅) rfl ?_
  · intro x hx y _
    rw [Finset.mem_singleton.mp hx, (hzero μ).mpr rfl]
    exact Nat.zero_le (r y)
  · intro x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    simpa using hself

private theorem hammingDist_le_walk_length {n : ℕ} {x y : Fin n → Bool}
    (p : (hypercube n).Walk x y) : hammingDist x y ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have hab' : hammingDist a b = 1 := hab
    calc
      hammingDist a c ≤ hammingDist a b + hammingDist b c := hammingDist_triangle a b c
      _ ≤ 1 + p.length := Nat.add_le_add (Nat.le_of_eq hab') ih
      _ = _ := by simp [Nat.add_comm]

private theorem exists_walk_length_eq_hammingDist {n : ℕ} (x y : Fin n → Bool) :
    ∃ p : (hypercube n).Walk x y, p.length = hammingDist x y := by
  generalize hk : hammingDist x y = k
  induction k generalizing x with
  | zero =>
    have hxy := hammingDist_eq_zero.mp hk
    subst x
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    have hxy : x ≠ y := hammingDist_ne_zero.mp (hk.trans_ne (Nat.succ_ne_zero k))
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hxy (funext h)
    let z := Function.update x i (y i)
    have hxz : (hypercube n).Adj x z := by
      change (Finset.univ.filter (fun j => x j ≠ z j)).card = 1
      have hdiff : Finset.univ.filter (fun j => x j ≠ z j) = {i} := by
        ext j
        by_cases hj : j = i
        · subst j
          simp [z, hi]
        · simp [z, hj]
      rw [hdiff, Finset.card_singleton]
    have hzy : hammingDist z y = k := by
      let differences := Finset.univ.filter (fun j => x j ≠ y j)
      have hiMem : i ∈ differences := by simp [differences, hi]
      have hdiff : Finset.univ.filter (fun j => z j ≠ y j) = differences.erase i := by
        ext j
        by_cases hj : j = i
        · subst j
          simp [z]
        · simp [z, differences, hj]
      change differences.card = k + 1 at hk
      change (Finset.univ.filter (fun j => z j ≠ y j)).card = k
      rw [hdiff, Finset.card_erase_of_mem hiMem, hk, Nat.add_sub_cancel]
    obtain ⟨p, hp⟩ := ih z hzy
    exact ⟨.cons hxz p, by simp only [SimpleGraph.Walk.length_cons, hp]⟩

/-- Shortest-walk distance in the Boolean hypercube counts differing coordinates. -/
private theorem hypercube_dist_eq_hammingDist {n : ℕ} (x y : Fin n → Bool) :
    (hypercube n).dist x y = hammingDist x y := by
  obtain ⟨p, hp⟩ := exists_walk_length_eq_hammingDist x y
  obtain ⟨q, hq⟩ := (show (hypercube n).Reachable x y from ⟨p⟩).exists_walk_length_eq_dist
  exact le_antisymm (hp ▸ SimpleGraph.dist_le p) (hq ▸ hammingDist_le_walk_length q)

/-- Membership bits indexed by an enumeration of the common support. -/
private noncomputable def finsetIndicator {α : Type*} [DecidableEq α]
    (support label : Finset α) (i : Fin support.card) : Bool :=
  decide ((support.equivFin.symm i).val ∈ label)

/-- The differing indicator coordinates correspond bijectively to the symmetric difference. -/
private theorem hammingDist_finsetIndicator {α : Type*} [DecidableEq α]
    {support S T : Finset α} (hS : S ⊆ support) (hT : T ⊆ support) :
    hammingDist (finsetIndicator support S) (finsetIndicator support T) = (S ∆ T).card := by
  have hmem (i : Fin support.card) :
      i ∈ Finset.univ.filter (fun j => finsetIndicator support S j ≠ finsetIndicator support T j) ↔
        (support.equivFin.symm i).val ∈ S ∆ T := by
    simp only [finsetIndicator, Finset.mem_symmDiff]
    by_cases hSi : (support.equivFin.symm i).val ∈ S <;>
      by_cases hTi : (support.equivFin.symm i).val ∈ T <;> simp [hSi, hTi]
  unfold hammingDist
  refine Finset.card_bij (fun i _ => (support.equivFin.symm i).val)
    (fun i hi => (hmem i).mp hi) ?_ ?_
  · intro i _ j _ hij
    exact support.equivFin.symm.injective (Subtype.ext hij)
  · intro a ha
    have has : a ∈ support :=
      (Finset.mem_symmDiff.mp ha).elim (fun h => hS h.1) (fun h => hT h.1)
    let a' : ↥support := ⟨a, has⟩
    have hval : (support.equivFin.symm (support.equivFin a')).val = a :=
      congrArg Subtype.val (support.equivFin.symm_apply_apply a')
    refine ⟨support.equivFin a', (hmem _).mpr ?_, hval⟩
    rwa [hval]

/-- A finite family of labels fits in a cube indexed by their union. -/
private theorem exists_hypercube_labels {ι : Type*} [Fintype ι] (label : ι → Finset ℕ) :
    ∃ n : ℕ, ∃ encode : ι → Fin n → Bool, ∀ u v,
      (hypercube n).dist (encode u) (encode v) = (label u ∆ label v).card := by
  let support := Finset.univ.biUnion label
  have hsub (u : ι) : label u ⊆ support := by
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, ha⟩
  refine ⟨support.card, fun u => finsetIndicator support (label u), ?_⟩
  intro u v
  rw [hypercube_dist_eq_hammingDist]
  exact hammingDist_finsetIndicator (hsub u) (hsub v)

/-- Symmetric-difference distance labels on a finite preconnected graph give a cube embedding. -/
private theorem exists_isometric_hypercube_embedding {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Preconnected) (label : V → Finset ℕ)
    (hlabel : ∀ u v, G.dist u v = (label u ∆ label v).card) :
    ∃ n : ℕ, ∃ encode : V ↪ (Fin n → Bool), ∀ u v,
      (hypercube n).dist (encode u) (encode v) = G.dist u v := by
  obtain ⟨n, encode, hencode⟩ := exists_hypercube_labels label
  have hdist (u v : V) : (hypercube n).dist (encode u) (encode v) = G.dist u v :=
    (hencode u v).trans (hlabel u v).symm
  have hinj : Function.Injective encode := by
    intro u v huv
    apply (hG u v).dist_eq_zero_iff.mp
    rw [← hdist u v, huv, SimpleGraph.dist_self]
  exact ⟨n, ⟨encode, hinj⟩, hdist⟩

/-- A finite connected graph with a medico root and no induced `K_{2,3}`
admits a distance-preserving embedding into a finite Boolean hypercube. -/
theorem exists_isometric_hypercube_embedding_of_medico {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {μ : V} (hμ : Medico G μ)
    (hNoK23 : ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsIndContained G) :
    ∃ n : ℕ, ∃ encode : V ↪ (Fin n → Bool), ∀ x y,
      (hypercube n).dist (encode x) (encode y) = G.dist x y := by
  classical
  let := Fintype.ofFinite V
  suffices hlabels : ∃ label : V → Finset ℕ, label μ = ∅ ∧
      ∀ x y, G.dist x y = (label x ∆ label y).card by
    obtain ⟨label, _, hmetric⟩ := hlabels
    exact exists_isometric_hypercube_embedding G hconn.preconnected label hmetric
  apply exists_finset_label_of_rank_extension (G.dist μ) μ G.dist
    (fun _ => hconn.dist_eq_zero_iff.trans eq_comm) G.dist_self
  intro S v hroot hv hvpos hbefore hbelow label hrootLabel hmetric
  have hμv : μ ≠ v := by
    intro heq
    subst v
    simp at hvpos
  obtain ⟨p, hp, _, _⟩ := exists_rooted_predecessor_on_geodesic hconn hμ (x := μ)
    (by simpa only [dist_self] using Nat.zero_le (G.dist μ v)) hμv
  by_cases hsecond : ∃ q, RootedPredecessor G μ v q ∧ p ≠ q
  · obtain ⟨q, hq, hpq⟩ := hsecond
    have hdelete := predecessor_label_eq_erase_union hconn hμ
      hNoK23 hroot hbelow hrootLabel hmetric hp hq hpq
    apply extend_labels hv hmetric
    intro x hx
    rw [symmDiff_comm]
    exact dist_eq_card_symmDiff_of_multiple_predecessors hconn hμ hroot hv hbelow
      hrootLabel hmetric hdelete hp hq hpq hx (hbefore x hx)
  · have hunique (q : V) (hq : RootedPredecessor G μ v q) : q = p := by
      by_contra hqp
      exact hsecond ⟨q, hq, Ne.symm hqp⟩
    have hpS : p ∈ S := hbelow p (Nat.lt_of_succ_le (le_of_eq hp.2))
    exact exists_label_extension_of_single_predecessor hconn hμ hv hpS hbefore hunique hmetric

end D5.S3.Combinatorics.Graph.Distances.MedicoPartialCube
