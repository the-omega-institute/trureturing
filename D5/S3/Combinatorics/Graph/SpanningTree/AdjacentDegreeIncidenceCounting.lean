/- GID: D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceCounting
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceCounting
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceExchanges]
   utility: none
   digest: Bounds for the number of leaf incidences in the branches of a partial tree. -/

import D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeIncidenceExchanges

/-! # Incidence counts along paths and off-path subtrees -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension

open SimpleGraph Finset
open scoped Classical

variable {V : Type*}

noncomputable local instance (priority := 2000) (G : SimpleGraph V) :
    DecidableRel G.Adj := Classical.decRel _

open private reaches_cut_endpoint awayFromEdge BranchIndex branchHead branchRoot branchHead_eq_or
  branchComponentEquiv card_branchIndex_of_tight branchVertices mem_branchVertices
  not_reachable_across_branch_stem boundary_incidence_y_branch boundary_incidence_x_branch
  not_reachable_across_tree_cut from
  D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeBranches

open private reachable_delete_edge_of_not_reachable degree_eq_two_of_leaf_adj_to_child
  path_pieces_reachable_after_cut off_path_adjacent_incidence_le_one from
  D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeIncidenceExchanges

-- The descendant set of v consists of the vertices on its side of the parent edge.
private noncomputable def cutSubtree [Fintype V] (T : SimpleGraph V) (p v : V) : Finset V :=
  Finset.univ.filter fun w => (T.deleteEdges {s(p, v)}).Reachable v w

private theorem mem_cutSubtree [Fintype V] {T : SimpleGraph V} {p v w : V} :
    w ∈ cutSubtree T p v ↔ (T.deleteEdges {s(p, v)}).Reachable v w := by
  simp [cutSubtree]

private theorem cutSubtree_child_subset [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {p v c : V} (hvc : T.Adj v c) (hcp : c ≠ p) : cutSubtree T v c ⊆ cutSubtree T p v := by
  intro w hw
  have hsep := not_reachable_across_tree_cut hT hvc Reachable.rfl Reachable.rfl
  have hw' := reachable_delete_edge_of_not_reachable (z := p) (mem_cutSubtree.mp hw)
    (fun h => hsep h.symm)
  have hreach : (T.deleteEdges {s(p, v)}).Reachable c w := by
    rw [Sym2.eq_swap (a := v) (b := p)] at hw'
    exact hw'.mono (deleteEdges_mono (deleteEdges_le _))
  have he : (T.deleteEdges {s(p, v)}).Adj v c := deleteEdges_adj.mpr
    ⟨hvc, fun h => (Sym2.eq_iff.mp h).elim (fun h => hvc.ne h.2.symm) (fun h => hcp h.2)⟩
  exact mem_cutSubtree.mpr (he.reachable.trans hreach)

private theorem cutSubtree_sum [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {p v : V} (f : V → ℤ) :
    (∑ w ∈ cutSubtree T p v, f w) =
      f v + ∑ c ∈ (T.neighborFinset v).erase p, ∑ w ∈ cutSubtree T v c, f w := by
  let C := (T.neighborFinset v).erase p
  have hn {c : V} (hc : c ∈ C) : c ≠ p ∧ T.Adj v c := by simpa [C] using hc
  have hroot {c : V} (hc : c ∈ C) : v ∉ cutSubtree T v c := fun h =>
    not_reachable_across_tree_cut hT (hn hc).2 Reachable.rfl Reachable.rfl
      (mem_cutSubtree.mp h).symm
  have hdisj : Set.PairwiseDisjoint (↑C : Set V) (cutSubtree T v) := by
    intro c hc d hd hcd
    apply Finset.disjoint_left.mpr
    intro w hwc hwd
    have hw' := mem_cutSubtree.mp (cutSubtree_child_subset hT (hn hd).2 hcd.symm hwd)
    rw [Sym2.eq_swap (a := c) (b := v)] at hw'
    exact not_reachable_across_tree_cut hT (hn hc).2 hw' (mem_cutSubtree.mp hwc)
      Reachable.rfl
  have hpart : cutSubtree T p v = insert v (C.biUnion (cutSubtree T v)) := by
    ext w
    rw [Finset.mem_insert, Finset.mem_biUnion]
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · by_cases hwv : w = v
      · exact Or.inl hwv
      obtain ⟨q, hq⟩ := (mem_cutSubtree.mp hw).exists_isPath
      have hqn : ¬q.Nil := fun h => hwv h.eq.symm
      have he := deleteEdges_adj.mp (q.adj_snd hqn)
      have hcp : q.snd ≠ p := fun h => he.2 (by
        rw [h, Sym2.eq_swap (a := v) (b := p)]
        exact Set.mem_singleton _)
      let tail := q.tail.mapLe (deleteEdges_le {s(p, v)})
      have htrail := hq.isTrail.edges_nodup
      rw [← q.cons_tail_eq hqn, Walk.edges_cons, List.nodup_cons] at htrail
      exact Or.inr ⟨q.snd, by simp [C, hcp, he.1], mem_cutSubtree.mpr
        (reachable_deleteEdges_iff_exists_walk.mpr
          ⟨tail, by simpa only [tail, Walk.edges_mapLe_eq_edges] using htrail.1⟩)⟩
    · rcases hw with rfl | ⟨c, hc, hw⟩
      · exact mem_cutSubtree.mpr Reachable.rfl
      · exact cutSubtree_child_subset hT (hn hc).2 (hn hc).1 hw
  rw [hpart, Finset.sum_insert (fun h => by
    obtain ⟨c, hc, hv⟩ := Finset.mem_biUnion.mp h
    exact hroot hc hv), Finset.sum_biUnion hdisj]

private noncomputable def leafIncidence [Fintype V] (G : SimpleGraph V) {X : Finset V}
    (U : Finset (↑X : Type _)) (v : (↑X : Type _)) : ℕ :=
  #(U.filter fun u => G.Adj u.val v.val)

private noncomputable def subtreeScore [Fintype V] (G : SimpleGraph V) {X : Finset V}
    (T : SimpleGraph (↑X : Type _)) (U : Finset (↑X : Type _)) (p v : (↑X : Type _)) : ℤ :=
  ∑ w ∈ cutSubtree T p v, (1 - (leafIncidence G U w : ℤ))

-- The score of every descendant subtree, with the tight-edge premise at heavy vertices.
private theorem off_path_subtree_incidence_bounds [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) {X : Finset V}
    {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ v, T.degree v ≤ k)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {s r : (↑X : Type _)} (hsr : T.Adj s r) (hs : 3 ≤ T.degree s)
    (U : Finset (↑X : Type _)) (hUc : #U ≤ k)
    (hU : ∀ u ∈ U, T.degree u = 1 ∧ (T.deleteEdges {s(s, r)}).Reachable s u)
    (hno : ∀ u ∈ U, ∀ v, T.degree v = 1 → ¬ G.Adj u.val v.val)
    (htight : ∀ v ∈ cutSubtree T s r, 2 ≤ leafIncidence G U v → T.degree v < k →
      ∃ c, T.Adj v c ∧ T.degree v + T.degree c = k + 2) :
    let m := leafIncidence G U
    let S := subtreeScore G T U
    (1 ≤ S s r ∧ (3 ≤ T.degree r → (T.degree r : ℤ) ≤ S s r)) ∧
      ∀ p v, T.Adj p v → (p = s ∨ p ∈ cutSubtree T s r) →
        cutSubtree T p v ⊆ cutSubtree T s r →
        0 ≤ S p v ∧ (m v < 2 ∨ T.degree v < k → 1 ≤ S p v) ∧
          (m v = 0 → 3 ≤ T.degree v → (T.degree v : ℤ) ≤ S p v) := by
  intro m S
  let Q := cutSubtree T s r
  have incidence {v : (↑X : Type _)} (hv : 0 < m v) : ∃ u ∈ U, G.Adj u.val v.val := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hv
    exact ⟨u, Finset.mem_filter.mp hu⟩
  have outside {u : (↑X : Type _)} (hu : u ∈ U) : u ∉ Q := fun h =>
    not_reachable_across_tree_cut hT.2.1 hsr (hU u hu).2 (mem_cutSubtree.mp h) Reachable.rfl
  have parent_two {p v : (↑X : Type _)} (hpv : T.Adj p v) (hp : p = s ∨ p ∈ Q)
      (hsub : cutSubtree T p v ⊆ Q) (hm : 0 < m v) : T.degree p = 2 := by
    obtain ⟨u, hu, huv⟩ := incidence hm
    have hup : u ≠ p := by
      rcases hp with rfl | hp
      · intro h
        have hd := (hU u hu).1
        rw [h] at hd
        omega
      · exact fun h => outside hu (h.symm ▸ hp)
    exact degree_eq_two_of_leaf_adj_to_child (by omega) hT hdeg hmin hpv hup
      (hU u hu).1 huv (fun h => outside hu (hsub (mem_cutSubtree.mpr h)))
  have bounds (n : ℕ) (p v : (↑X : Type _)) (hpv : T.Adj p v) (hp : p = s ∨ p ∈ Q)
      (hsub : cutSubtree T p v ⊆ Q) (hn : #(cutSubtree T p v) = n) :
      0 ≤ S p v ∧ (m v < 2 ∨ T.degree v < k → 1 ≤ S p v) ∧
        (m v = 0 → 3 ≤ T.degree v → (T.degree v : ℤ) ≤ S p v) := by
    induction n using Nat.strong_induction_on generalizing p v with
    | h n ih =>
      let C := (T.neighborFinset v).erase p
      have hvc {c : (↑X : Type _)} (hc : c ∈ C) : c ≠ p ∧ T.Adj v c := by
        simpa [C] using hc
      have hvQ : v ∈ Q := hsub (mem_cutSubtree.mpr Reachable.rfl)
      have child_sub {c : (↑X : Type _)} (hc : c ∈ C) :
          cutSubtree T v c ⊆ cutSubtree T p v :=
        cutSubtree_child_subset hT.2.1 (hvc hc).2 (hvc hc).1
      have child_bounds {c : (↑X : Type _)} (hc : c ∈ C) := by
        have hlt : #(cutSubtree T v c) < n := by
          rw [← hn]
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨child_sub hc, ?_⟩
          intro he
          have hv : v ∈ cutSubtree T v c := he ▸ mem_cutSubtree.mpr Reachable.rfl
          exact not_reachable_across_tree_cut hT.2.1 (hvc hc).2 Reachable.rfl Reachable.rfl
            (mem_cutSubtree.mp hv).symm
        exact ih _ hlt v c (hvc hc).2 (Or.inr hvQ) ((child_sub hc).trans hsub) rfl
      have child_empty (hbranch : 3 ≤ T.degree v) {c : (↑X : Type _)} (hc : c ∈ C) :
          m c = 0 := by
        by_contra! h
        have := parent_two (hvc hc).2 (Or.inr hvQ) ((child_sub hc).trans hsub) (by omega)
        omega
      have adjacent_light (hm : 0 < m v) {c : (↑X : Type _)} (hc : c ∈ C)
          (hmc : 0 < m c) : m v ≤ 1 ∧ m c ≤ 1 :=
        off_path_adjacent_incidence_le_one (by omega) hT hdeg hmin hsr hs (hvc hc).2
          (mem_cutSubtree.mp hvQ)
          (mem_cutSubtree.mp (hsub (child_sub hc (mem_cutSubtree.mpr Reachable.rfl))))
          U hU (Finset.card_pos.mp hm) (Finset.card_pos.mp hmc)
      have child_light (hm : 0 < m v) {c : (↑X : Type _)} (hc : c ∈ C) : m c < 2 := by
        by_cases hmc : 0 < m c
        · exact Nat.lt_succ_of_le (adjacent_light hm hc hmc).2
        · omega
      have hscore : S p v = 1 - (m v : ℤ) + ∑ c ∈ C, S v c := by
        simpa only [S, C, m, subtreeScore] using
          cutSubtree_sum hT.2.1 (p := p) (v := v) (fun w => 1 - (leafIncidence G U w : ℤ))
      have hcard : #C = T.degree v - 1 := by
        dsimp [C]
        rw [Finset.card_erase_of_mem ((T.mem_neighborFinset v p).mpr hpv.symm),
          card_neighborFinset_eq_degree]
      have sum_ones {D : Finset (↑X : Type _)} (h : ∀ c ∈ D, 1 ≤ S v c) :
          (#D : ℤ) ≤ ∑ c ∈ D, S v c := by
        simpa using Finset.sum_le_sum h
      have hmCap : m v ≤ k := (Finset.card_filter_le _ _).trans hUc
      have hpos : 0 < T.degree v := (T.degree_pos_iff_exists_adj v).mpr ⟨p, hpv.symm⟩
      by_cases hm : m v = 0
      · have hsum : 0 ≤ ∑ c ∈ C, S v c := Finset.sum_nonneg fun c hc => (child_bounds hc).1
        refine ⟨by omega, fun _ => by omega, fun _ hbranch => ?_⟩
        have hsum := sum_ones (D := C) fun c hc =>
          (child_bounds hc).2.1 (Or.inl (by rw [child_empty hbranch hc]; decide))
        omega
      have hmPos : 0 < m v := by omega
      obtain ⟨u, hu, huv⟩ := incidence hmPos
      have hvDeg : 2 ≤ T.degree v := by
        have hne : T.degree v ≠ 1 := fun h => hno u hu v h huv
        omega
      by_cases hmOne : m v = 1
      · have hsum := sum_ones (D := C) fun c hc =>
          (child_bounds hc).2.1 (Or.inl (child_light hmPos hc))
        exact ⟨by omega, fun _ => by omega, fun h => (hm h).elim⟩
      by_cases hvMax : T.degree v = k
      · have hbranch : 3 ≤ T.degree v := by omega
        have hsum := sum_ones (D := C) fun c hc =>
          (child_bounds hc).2.1 (Or.inl (by rw [child_empty hbranch hc]; decide))
        exact ⟨by omega, fun h => by omega, fun h => (hm h).elim⟩
      have hmHeavy : 2 ≤ m v := by omega
      obtain ⟨c, he, htc⟩ := htight v hvQ hmHeavy (lt_of_le_of_ne (hdeg v) hvMax)
      have hpTwo := parent_two hpv hp hsub hmPos
      have hcDeg : 3 ≤ T.degree c := by have := hdeg v; omega
      have hcp : c ≠ p := fun h => by rw [h] at hcDeg; omega
      have hc : c ∈ C := Finset.mem_erase.mpr ⟨hcp, (T.mem_neighborFinset v c).mpr he⟩
      have hmc : m c = 0 := by
        by_contra! h
        have := (adjacent_light hmPos hc (by omega)).1
        omega
      have hcScore := (child_bounds hc).2.2 hmc hcDeg
      have hsum := sum_ones (D := C.erase c) fun b hb =>
        (child_bounds (Finset.mem_of_mem_erase hb)).2.1
          (Or.inl (child_light hmPos (Finset.mem_of_mem_erase hb)))
      rw [Finset.card_erase_of_mem hc] at hsum
      have hsplit := Finset.sum_erase_add C (S v) hc
      exact ⟨by omega, fun _ => by omega, fun h => (hm h).elim⟩
  have all p v hpv hp hsub := bounds #(cutSubtree T p v) p v hpv hp hsub rfl
  have hrZero : m r = 0 := by
    by_contra! h
    have := parent_two hsr (Or.inl rfl) (Finset.Subset.refl _) (by omega)
    omega
  have hr := all s r hsr (Or.inl rfl) (Finset.Subset.refl _)
  exact ⟨⟨hr.2.1 (Or.inl (by omega)), hr.2.2 hrZero⟩, all⟩

-- A heavy vertex sees an external branch leaf, so the boundary criteria supply its tight edge.
private theorem branch_off_path_incidence_bounds [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) {X : Finset V}
    {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ v, T.degree v ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
      IsBoundedTreeOn G k Y R → #Y ≤ #X)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {w : V} (hw : w ∉ X) {x y : (↑X : Type _)} (hyw : G.Adj y.val w)
    (hxy : T.Adj x y) (htight : T.degree x + T.degree y = k + 2)
    (u : BranchIndex T x y → (↑X : Type _))
    (hu : ∀ i, u i ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i) ∧
      T.degree (u i) = 1)
    (hindep : G.IsIndepSet (((leaves T).image Subtype.val : Finset V) : Set V))
    {j : BranchIndex T x y} {s r : (↑X : Type _)} (hsr : T.Adj s r) (hs : 3 ≤ T.degree s)
    (hQ : cutSubtree T s r ⊆ branchVertices (branchComponentEquiv hT.2.1 hxy j))
    (hoff : ∀ i, u i ∉ cutSubtree T s r)
    (hxside : ∀ {i : BranchIndex T x y}, i ≠ j → branchHead i = x → branchHead j = x →
      ∀ v ∈ cutSubtree T s r, G.Adj (u i).val v.val →
        ∃ c, T.Adj v c ∧ T.degree v + T.degree c = k + 2) :
    let U := Finset.univ.image u
    1 ≤ subtreeScore G T U s r ∧
      (3 ≤ T.degree r → (T.degree r : ℤ) ≤ subtreeScore G T U s r) := by
  intro U
  have hk' : 2 ≤ k := by omega
  have hUc : #U ≤ k := by
    calc
      #U ≤ #(Finset.univ : Finset (BranchIndex T x y)) := Finset.card_image_le
      _ = k := (Finset.card_univ).trans (card_branchIndex_of_tight hxy htight)
  have hU {a : (↑X : Type _)} (ha : a ∈ U) :
      T.degree a = 1 ∧ (T.deleteEdges {s(s, r)}).Reachable s a := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨(hu i).2, ?_⟩
    rcases reaches_cut_endpoint hT.2.1 s r (u i) with h | h
    · exact h.symm
    · exact (hoff i (mem_cutSubtree.mpr h.symm)).elim
  have hno (a : (↑X : Type _)) (ha : a ∈ U) (v : (↑X : Type _)) (hv : T.degree v = 1) :
      ¬ G.Adj a.val v.val := by
    intro he
    exact hindep (Finset.mem_image.mpr ⟨a, by simp [(hU ha).1], rfl⟩)
      (Finset.mem_image.mpr ⟨v, by simp [hv], rfl⟩) he.ne he
  have hexternal {v : (↑X : Type _)} (hm : 2 ≤ leafIncidence G U v) :
      ∃ i, i ≠ j ∧ G.Adj (u i).val v.val := by
    by_contra h
    have hsingle : leafIncidence G U v ≤ 1 := by
      apply Finset.card_le_one.mpr
      have heq {a : (↑X : Type _)} (ha : a ∈ U.filter fun b => G.Adj b.val v.val) :
          a = u j := by
        obtain ⟨ha, hev⟩ := Finset.mem_filter.mp ha
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        have hij : i = j := Classical.not_not.mp (fun hn => h ⟨i, hn, hev⟩)
        rw [hij]
      exact fun _ ha _ hb => (heq ha).trans (heq hb).symm
    omega
  refine (off_path_subtree_incidence_bounds hk hT hdeg hmin hsr hs U hUc
    (fun _ => hU) hno ?_).1
  intro v hv hm _
  obtain ⟨i, hij, hiv⟩ := hexternal hm
  rcases branchHead_eq_or j with hj | hj
  · rcases branchHead_eq_or i with hi | hi
    · exact hxside hij hi hj v hv hiv
    · exact boundary_incidence_x_branch hk' hT hdeg hmax hw hyw hxy htight hi hj
        (hu i).2 (hu i).1 (hQ hv) hiv
  · exact (boundary_incidence_y_branch hk' hT hdeg hmax hw hyw hxy htight hij hj
      (hu i).2 (hu i).1 (hQ hv) hiv).2

-- A tight predecessor takes priority over a tight successor.
private noncomputable def tightPathGroup (k : ℕ) (d : ℕ → ℕ) (i : ℕ) : Finset ℕ :=
  if d (i - 1) + d i = k + 2 then {i - 1, i}
  else if d i + d (i + 1) = k + 2 then {i - 1, i, i + 1}
  else {i}

private theorem tightPathGroup_mem {k i a : ℕ} {d : ℕ → ℕ}
    (ha : a ∈ tightPathGroup k d i) :
    a = i - 1 ∨ a = i ∨ (a = i + 1 ∧ d (i - 1) + d i ≠ k + 2 ∧
      d i + d (i + 1) = k + 2) := by
  unfold tightPathGroup at ha
  split at ha
  · exact (show a = i - 1 ∨ a = i from by simpa using ha).imp_right Or.inl
  · rename_i hl
    split at ha
    · rename_i hr
      rcases (show a = i - 1 ∨ a = i ∨ a = i + 1 from by simpa using ha) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h, hl, hr⟩)
    · exact Or.inr (Or.inl (by simpa using ha))

-- The path is indexed from 1, with its stem at index 0 and its leaf at n.
-- Each b i is the sum of the scores of subtrees attached off the path at i.
private theorem path_incidence_score {k n : ℕ} {d m : ℕ → ℕ} {b : ℕ → ℤ}
    (_hk : 3 ≤ k) (hn : 1 ≤ n) (hfirst : m 1 ≤ 1) (hlast : m n = 0) (hdlast : d n = 1)
    (hcap : ∀ i, d i ≤ k) (hmcap : ∀ i, m i ≤ k)
    (hb : ∀ i ∈ Finset.Icc 1 n, 0 ≤ b i)
    (hchildren : ∀ i ∈ Finset.Ico 1 n, (d i : ℤ) - 2 ≤ b i)
    (hpred : ∀ i ∈ Finset.Ico 1 n, 2 ≤ m i → d (i - 1) = 2 ∧ m (i - 1) + m i ≤ k)
    (hsucc : ∀ i ∈ Finset.Ico 1 n, 2 ≤ m i → m (i + 1) ≤ 1)
    (hoff : ∀ i ∈ Finset.Ico 1 n, 2 ≤ m i →
      d (i - 1) + d i ≠ k + 2 → d i + d (i + 1) ≠ k + 2 → (k : ℤ) - 1 ≤ b i) :
    1 ≤ ∑ i ∈ Finset.Icc 1 n, (1 - (m i : ℤ) + b i) := by
  let I := Finset.Ico 1 n
  let H := I.filter fun i => 2 ≤ m i
  let score (i : ℕ) : ℤ := 1 - (m i : ℤ) + b i
  have hmem {i : ℕ} (hi : i ∈ H) : i ∈ I ∧ 2 ≤ m i := Finset.mem_filter.mp hi
  have hlo {i : ℕ} (hi : i ∈ H) : 2 ≤ i := by
    have hi₀ := Finset.mem_Ico.mp (hmem hi).1
    have hi₁ := (hmem hi).2
    by_contra! h
    have he : i = 1 := by omega
    rw [he] at hi₁
    omega
  have hI {i : ℕ} (hi : i ∈ H) : tightPathGroup k d i ⊆ I := by
    intro a ha
    obtain ⟨hi₀, hi₁⟩ := Finset.mem_Ico.mp (hmem hi).1
    have hi₂ := hlo hi
    rcases tightPathGroup_mem ha with h | h | ⟨h, _, hr⟩
    · exact Finset.mem_Ico.mpr (by omega)
    · exact h.symm ▸ (hmem hi).1
    · have hdi := hcap i
      have hlt : i + 1 < n := by
        by_contra! hh
        have he : i + 1 = n := by omega
        rw [he, hdlast] at hr
        omega
      exact Finset.mem_Ico.mpr (by omega)
  have hdisj : Set.PairwiseDisjoint (↑H : Set ℕ) (tightPathGroup k d) := by
    have ordered {i j : ℕ} (hi : i ∈ H) (hj : j ∈ H) (hij : i < j) :
        Disjoint (tightPathGroup k d i) (tightPathGroup k d j) := by
      apply Finset.disjoint_left.mpr
      intro a hai haj
      have hp := hpred i (hmem hi).1 (hmem hi).2
      have hq := hpred j (hmem hj).1 (hmem hj).2
      have hs := hsucc i (hmem hi).1 (hmem hi).2
      have hjm := (hmem hj).2
      have hgap : i + 2 ≤ j := by
        by_contra! h
        have he : j = i + 1 := by omega
        rw [he] at hjm
        omega
      have hlo' := hlo hj
      have ha : i + 1 ≤ a := by rcases tightPathGroup_mem haj with h | h | ⟨h, _, _⟩ <;> omega
      rcases tightPathGroup_mem hai with h | h | ⟨h, hl, hr⟩
      · omega
      · omega
      · have he : j - 1 = i + 1 := by
          rcases tightPathGroup_mem haj with h' | h' | ⟨h', _, _⟩ <;> omega
        rw [he] at hq
        omega
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact ordered hi hj h
    · exact (ordered hj hi h).symm
  have hgroup {i : ℕ} (hi : i ∈ H) : 0 ≤ ∑ a ∈ tightPathGroup k d i, score a := by
    obtain ⟨hiI, him⟩ := hmem hi
    obtain ⟨hi₀, hi₁⟩ := Finset.mem_Ico.mp hiI
    have hleft := hlo hi
    have hpa := hchildren (i - 1) (Finset.mem_Ico.mpr (by omega))
    have hzi := hchildren i hiI
    have hp := hpred i hiI him
    have hmi := hmcap i
    unfold tightPathGroup
    split
    · rename_i hl
      rw [Finset.sum_insert (by simp; omega), Finset.sum_singleton]
      dsimp [score]
      omega
    · rename_i hl
      split
      · rename_i hr
        have hsuccm := hsucc i hiI him
        have hsuccI : i + 1 < n := by
          by_contra! hh
          have he : i + 1 = n := by omega
          have hd := hcap i
          rw [he, hdlast] at hr
          omega
        have hbi := hchildren (i + 1) (Finset.mem_Ico.mpr (by omega))
        rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_singleton]
        dsimp [score]
        omega
      · rename_i hr
        rw [Finset.sum_singleton]
        dsimp [score]
        have := hoff i hiI him hl hr
        omega
  let C := H.biUnion (tightPathGroup k d)
  have hCI : C ⊆ I := by
    intro a ha
    obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp ha
    exact hI hi hai
  have hunused : ∀ i ∈ I, i ∉ C → 0 ≤ score i := by
    intro i hi hni
    have hmi : m i ≤ 1 := by
      by_contra! h
      apply hni
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩, by
        unfold tightPathGroup
        split
        · simp
        · split <;> simp⟩
    have hi' := Finset.mem_Ico.mp hi
    have := hb i (Finset.mem_Icc.mpr (by omega))
    dsimp [score]
    omega
  have hsum : 0 ≤ ∑ i ∈ I, score i := by
    calc
      0 ≤ ∑ i ∈ H, ∑ a ∈ tightPathGroup k d i, score a := Finset.sum_nonneg (fun _ => hgroup)
      _ = ∑ i ∈ C, score i := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ i ∈ I, score i := Finset.sum_le_sum_of_subset_of_nonneg hCI hunused
  have hend : n ∉ I := by simp [I]
  have hsplit : Finset.Icc 1 n = insert n I := by
    ext i
    simp only [I, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hbn := hb n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  change 1 ≤ ∑ i ∈ Finset.Icc 1 n, score i
  rw [hsplit, Finset.sum_insert hend]
  dsimp [score] at *
  omega

-- Split a path at the edge following index i.
private theorem path_step {T : SimpleGraph V} {a z : V} {P : T.Walk a z}
    (hP : P.IsPath) {i : ℕ} (hi : i < P.length) :
    ∃ q : T.Walk (P.getVert (i + 1)) z,
      ((P.take i).append (Walk.cons (P.adj_getVert_succ hi) q)).IsPath := by
  let R := P.drop i
  have hn : ¬ R.Nil := by
    rw [Walk.not_nil_iff_lt_length, Walk.drop_length]
    omega
  have hs : R.snd = P.getVert (i + 1) := by
    exact P.drop_getVert i 1
  let q := R.tail.copy hs rfl
  refine ⟨q, ?_⟩
  have he : Walk.cons (P.adj_getVert_succ hi) q = R := by
    simpa [q, hs] using R.cons_tail_eq hn
  rw [he, Walk.append_take_drop_eq]
  exact hP

private theorem path_leaf_mem_cutSubtree [Fintype V] {T : SimpleGraph V} {a z : V}
    {P : T.Walk a z} (hP : P.IsPath) {i : ℕ} (hi : i < P.length) :
    z ∈ cutSubtree T (P.getVert i) (P.getVert (i + 1)) := by
  obtain ⟨q, hq⟩ := path_step hP hi
  exact mem_cutSubtree.mpr (path_pieces_reachable_after_cut _ _ q hq).2

-- The path's off-path subtree scores add to its entire descendant score.
private theorem subtreeScore_ge_one_of_path [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) {X : Finset V} {T : SimpleGraph (↑X : Type _)} (hT : T.IsTree)
    (U : Finset (↑X : Type _)) (hU : #U ≤ k) (hcap : ∀ v, T.degree v ≤ k)
    {a z : (↑X : Type _)} (P : T.Walk a z) (hP : P.IsPath) (hn : 1 ≤ P.length)
    (hz : T.degree z = 1) (hmz : leafIncidence G U z = 0)
    (hfirst : leafIncidence G U (P.getVert 1) ≤ 1)
    (hpred : ∀ i, 1 ≤ i → i < P.length → 2 ≤ leafIncidence G U (P.getVert i) →
      T.degree (P.getVert (i - 1)) = 2 ∧
      leafIncidence G U (P.getVert (i - 1)) + leafIncidence G U (P.getVert i) ≤ k)
    (hsucc : ∀ i, 1 ≤ i → i < P.length → 2 ≤ leafIncidence G U (P.getVert i) →
      leafIncidence G U (P.getVert (i + 1)) ≤ 1)
    (htight : ∀ i, 1 ≤ i → i < P.length → 2 ≤ leafIncidence G U (P.getVert i) →
      ∃ c, T.Adj (P.getVert i) c ∧ T.degree (P.getVert i) + T.degree c = k + 2)
    (hoff : ∀ i, 1 ≤ i → i < P.length → ∀ c, T.Adj (P.getVert i) c →
      c ≠ P.getVert (i - 1) → c ≠ P.getVert (i + 1) →
      1 ≤ subtreeScore G T U (P.getVert i) c ∧
        (3 ≤ T.degree c → (T.degree c : ℤ) ≤ subtreeScore G T U (P.getVert i) c)) :
    1 ≤ subtreeScore G T U a (P.getVert 1) := by
  let n := P.length
  let v := P.getVert
  let d := fun i => T.degree (v i)
  let m := leafIncidence G U ∘ v
  let C (i : ℕ) := ((T.neighborFinset (v i)).erase (v (i - 1))).erase (v (i + 1))
  let F (i : ℕ) (c : (↑X : Type _)) := subtreeScore G T U (v i) c
  let b (i : ℕ) : ℤ := ∑ c ∈ C i, F i c
  have hend : v n = z := P.getVert_length
  have hprev (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : T.Adj (v (i - 1)) (v i) := by
    have he : i - 1 + 1 = i := by omega
    simpa [v, he] using P.adj_getVert_succ (i := i - 1) (by omega)
  have hnext (i : ℕ) (hi : i < n) : T.Adj (v i) (v (i + 1)) := P.adj_getVert_succ hi
  have hne (i : ℕ) (hi : 1 ≤ i) (hin : i < n) : v (i + 1) ≠ v (i - 1) := by
    intro he
    have := hP.getVert_injOn (x₁ := i + 1) (x₂ := i - 1) (by change i + 1 ≤ n; omega)
      (by change i - 1 ≤ n; omega) he
    omega
  have hnextMem (i : ℕ) (hi : 1 ≤ i) (hin : i < n) :
      v (i + 1) ∈ (T.neighborFinset (v i)).erase (v (i - 1)) :=
    Finset.mem_erase.mpr ⟨hne i hi hin, (T.mem_neighborFinset _ _).mpr (hnext i hin)⟩
  have hcard (i : ℕ) (hi : 1 ≤ i) (hin : i < n) : #(C i) = d i - 2 := by
    change #(((T.neighborFinset (v i)).erase (v (i - 1))).erase (v (i + 1))) = _
    rw [Finset.card_erase_of_mem (hnextMem i hi hin), Finset.card_erase_of_mem
      ((T.mem_neighborFinset _ _).mpr (hprev i hi hin.le).symm), card_neighborFinset_eq_degree]
    rfl
  have htwo (i : ℕ) (hi : 1 ≤ i) (hin : i < n) : 2 ≤ d i := by
    have hd := Finset.card_pos.mpr ⟨_, hnextMem i hi hin⟩
    rw [Finset.card_erase_of_mem ((T.mem_neighborFinset _ _).mpr (hprev i hi hin.le).symm),
      card_neighborFinset_eq_degree] at hd
    exact by change 2 ≤ T.degree (v i); omega
  have hoff' (i : ℕ) (hi : 1 ≤ i) (hin : i < n) (c : (↑X : Type _)) (hc : c ∈ C i) :
      1 ≤ F i c ∧ (3 ≤ T.degree c → (T.degree c : ℤ) ≤ F i c) := by
    obtain ⟨hc₁, hc⟩ := Finset.mem_erase.mp hc
    obtain ⟨hc₂, hc⟩ := Finset.mem_erase.mp hc
    exact hoff i hi hin c ((T.mem_neighborFinset _ _).mp hc) hc₂ hc₁
  have hsum (i : ℕ) (hi : 1 ≤ i) (hin : i < n) (S : Finset (↑X : Type _))
      (hS : S ⊆ C i) : (#S : ℤ) ≤ ∑ c ∈ S, F i c := by
    simpa using Finset.sum_le_sum (f := fun _ : (↑X : Type _) => (1 : ℤ))
      (fun c hc => (hoff' i hi hin c (hS hc)).1)
  have hempty : (T.neighborFinset (v n)).erase (v (n - 1)) = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [Finset.card_erase_of_mem ((T.mem_neighborFinset _ _).mpr (hprev n hn le_rfl).symm),
      card_neighborFinset_eq_degree, hend, hz]
  have hbend : b n = 0 := by simp [b, C, hempty]
  have hcount : 1 ≤ ∑ i ∈ Finset.Icc 1 n, (1 - (m i : ℤ) + b i) := by
    refine path_incidence_score (d := d) (m := m) (b := b) hk hn hfirst
      (by simpa [m, hend] using hmz)
      (by change T.degree (v n) = 1; rwa [hend]) (fun i => hcap _) (fun _ =>
      (Finset.card_filter_le _ _).trans hU) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨hi, hin⟩ := Finset.mem_Icc.mp hi
      by_cases he : i = n
      · simp [he, hbend]
      · exact (Int.natCast_nonneg _).trans (hsum i hi (lt_of_le_of_ne hin he) _ Subset.rfl)
    · intro i hi
      obtain ⟨hi, hin⟩ := Finset.mem_Ico.mp hi
      have hg := hsum i hi hin _ Subset.rfl
      rw [hcard i hi hin] at hg
      change ((d i - 2 : ℕ) : ℤ) ≤ b i at hg
      have := htwo i hi hin
      omega
    · intro i hi hm
      exact hpred i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2 hm
    · intro i hi hm
      exact hsucc i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2 hm
    · intro i hi hm hl hr
      obtain ⟨hi, hin⟩ := Finset.mem_Ico.mp hi
      obtain ⟨c, hc, hct⟩ := htight i hi hin hm
      change d i + T.degree c = k + 2 at hct
      have hcp : c ≠ v (i - 1) := by
        intro he
        rw [he] at hct
        exact hl (by rw [Nat.add_comm]; exact hct)
      have hcs : c ≠ v (i + 1) := by
        intro he
        rw [he] at hct
        exact hr hct
      have hcC : c ∈ C i := Finset.mem_erase.mpr
        ⟨hcs, Finset.mem_erase.mpr ⟨hcp, (T.mem_neighborFinset _ _).mpr hc⟩⟩
      have hd : d i ≤ k := hcap (v i)
      have hp : d (i - 1) = 2 := (hpred i hi hin hm).1
      have hcr : 3 ≤ T.degree c := by
        by_contra! h
        apply hl
        omega
      have hbig := (hoff' i hi hin c hcC).2 hcr
      have hs := hsum i hi hin ((C i).erase c) (Finset.erase_subset _ _)
      rw [Finset.card_erase_of_mem hcC, hcard i hi hin] at hs
      have he := Finset.sum_erase_add (s := C i) (F i) hcC
      change _ + _ = b i at he
      omega
  have htel (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
      subtreeScore G T U (v (j - 1)) (v j) =
        ∑ i ∈ Finset.Icc j n, (1 - (m i : ℤ) + b i) := by
    revert hj
    induction hjn using Nat.decreasingInduction with
    | of_succ j hjn ih =>
      intro hj
      have hI : Finset.Icc j n = insert j (Finset.Icc (j + 1) n) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      unfold subtreeScore at *
      rw [cutSubtree_sum hT, hI, Finset.sum_insert (by simp)]
      rw [← Finset.sum_erase_add (s := (T.neighborFinset (v j)).erase (v (j - 1))) (fun c =>
        ∑ w ∈ cutSubtree T (v j) c, (1 - (leafIncidence G U w : ℤ))) (hnextMem j hj hjn)]
      have he : j + 1 - 1 = j := by omega
      rw [he] at ih
      change 1 - (m j : ℤ) +
        (b j + ∑ w ∈ cutSubtree T (v j) (v (j + 1)), (1 - (leafIncidence G U w : ℤ))) = _
      rw [ih (by omega)]
      omega
    | self =>
      intro _
      have hI : Finset.Icc n n = {n} := Finset.Icc_self _
      unfold subtreeScore
      rw [cutSubtree_sum hT, hempty, Finset.sum_empty, hI, Finset.sum_singleton, hbend]
      rfl
  have h1 := htel 1 le_rfl hn
  rw [← h1] at hcount
  simpa [v] using hcount

private theorem cutSubtree_eq_branch [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} (hxy : T.Adj x y) (j : BranchIndex T x y) :
    cutSubtree T (branchHead j) (branchRoot j).val =
      branchVertices (branchComponentEquiv hT hxy j) := by
  let h := branchHead j
  let r := (branchRoot j).val
  have hr : r ∈ branchVertices (branchComponentEquiv hT hxy j) := by
    exact mem_branchVertices.mpr ⟨(branchRoot j).property, rfl⟩
  ext v
  rw [mem_cutSubtree]
  refine ⟨fun hv => by
    by_contra hn
    exact not_reachable_across_branch_stem hT hxy j hr hn hv, ?_⟩
  intro hv
  obtain ⟨hv, hvc⟩ := mem_branchVertices.mp hv
  have hne (a : awayFromEdge x y) : a.val ≠ h :=
    (branchHead_eq_or j).elim (fun hh => by simpa [h, hh] using a.property.1)
      (fun hh => by simpa [h, hh] using a.property.2)
  let f : T.induce (awayFromEdge x y) →g T.deleteEdges {s(h, r)} :=
    ⟨Subtype.val, fun {a b} hab => deleteEdges_adj.mpr ⟨hab, fun he =>
      (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he)).elim
        (fun he => hne a he.1) (fun he => hne b he.2)⟩⟩
  exact ((branchComponentEquiv hT hxy j).reachable_of_mem_supp rfl hvc).map f

private theorem leafIncidence_image [Fintype V] {G : SimpleGraph V} {X : Finset V}
    (U : Finset (↑X : Type _)) (v : (↑X : Type _)) :
    leafIncidence G U v = #((U.image Subtype.val).filter fun u => G.Adj v.val u) := by
  unfold leafIncidence
  rw [← Finset.card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext a
  constructor
  · intro ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hu, huv⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u, hu, rfl⟩, huv.symm⟩
  · intro ha
    obtain ⟨hu, hva⟩ := Finset.mem_filter.mp ha
    obtain ⟨u, huU, he⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huU, he.symm ▸ hva.symm⟩, he⟩

-- A predecessor can see only the same selected leaf as an external incidence at its successor.
private theorem predecessor_incidence_count [Fintype V] {G : SimpleGraph V} {X : Finset V}
    {J : Type*} [Fintype J] (u : J → (↑X : Type _)) (j : J)
    {a z : (↑X : Type _)}
    (hexchange : ∀ i t, i ≠ j → i ≠ t → G.Adj (u i).val z.val → ¬G.Adj (u t).val a.val)
    (hm : 2 ≤ leafIncidence G (Finset.univ.image u) z) :
    ∃ i, i ≠ j ∧ G.Adj (u i).val z.val ∧
      leafIncidence G (Finset.univ.image u) a ≤ 1 ∧
      leafIncidence G (Finset.univ.image u) a +
        leafIncidence G (Finset.univ.image u) z ≤ max 3 #(Finset.univ.image u) := by
  let U := Finset.univ.image u
  let M (v : (↑X : Type _)) := U.filter fun b => G.Adj b.val v.val
  change 2 ≤ #(M z) at hm
  have hsource {v b : (↑X : Type _)} (hb : b ∈ M v) :
      ∃ i, u i = b ∧ G.Adj (u i).val v.val := by
    obtain ⟨hb, hadj⟩ := Finset.mem_filter.mp hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨i, rfl, hadj⟩
  obtain ⟨i, hij, hiz⟩ : ∃ i, i ≠ j ∧ G.Adj (u i).val z.val := by
    by_contra! hn
    have hsub : M z ⊆ {u j} := by
      intro b hb
      obtain ⟨i, rfl, hi⟩ := hsource hb
      have : i = j := by by_contra h; exact hn i h hi
      simp [this]
    have hc := Finset.card_le_card hsub
    simp at hc
    omega
  refine ⟨i, hij, hiz, ?_⟩
  change #(M a) ≤ 1 ∧ #(M a) + #(M z) ≤ max 3 #U
  by_cases ha : M a = ∅
  · have h := Finset.card_filter_le (s := U) (fun b => G.Adj b.val z.val)
    exact ⟨by simp [ha], by simpa [ha, M] using h.trans (le_max_right 3 #U)⟩
  · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr ha
    obtain ⟨t, rfl, hta⟩ := hsource hb
    have hti : t = i := by
      by_contra hn
      exact hexchange i t hij (fun he => hn he.symm) hiz hta
    rw [hti] at hta
    have haSub : M a ⊆ {u i} := by
      intro b hb
      obtain ⟨t, rfl, ht⟩ := hsource hb
      have : t = i := by by_contra hn; exact hexchange i t hij (fun he => hn he.symm) hiz ht
      simp [this]
    have hzSub : M z ⊆ {u i, u j} := by
      intro b hb
      obtain ⟨t, rfl, ht⟩ := hsource hb
      by_cases htj : t = j
      · simp [htj]
      have : t = i := by by_contra hn; exact hexchange t i htj hn ht hta
      simp [this]
    have haCount := Finset.card_le_card haSub
    have hzCount := (Finset.card_le_card hzSub).trans (Finset.card_insert_le _ _)
    simp only [Finset.card_singleton] at haCount hzCount
    have := le_max_left 3 #U
    exact ⟨haCount, by omega⟩

end D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension
