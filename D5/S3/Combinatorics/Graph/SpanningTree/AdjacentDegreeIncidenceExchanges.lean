/- GID: D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceExchanges
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceExchanges
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeBranches]
   utility: none
   digest: Tree exchanges restricting cross-branch leaf incidences. -/

import D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeBranches

/-! # Exchanges for cross-branch leaf incidences -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension

open SimpleGraph Finset
open scoped Classical

variable {V : Type*}

noncomputable local instance (priority := 2000) (G : SimpleGraph V) :
    DecidableRel G.Adj := Classical.decRel _

open private degree_delete_edge attach_le isTree_attach degree_attach_some degree_attach_none
  liftOld_adj_some from
  D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension

open private extendCarrier maximal_tree_no_extension from
  D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreePartialTrees

open private reaches_cut_endpoint isTree_swap_across_cut awayFromEdge BranchIndex branchHead
  branchRoot branchHead_eq_or branchHead_adj_root branchComponentEquiv card_branchIndex_of_tight
  branchVertices mem_branchVertices existsUnique_branch_of_ne branch_reachable_after_central_cut
  not_reachable_across_branch_stem not_reachable_across_tree_cut no_y_side_leaf_adj_x
  degree_swap_across_cut degree_sum_le_after_leaf_exchange degree_eq_two_of_leaf_adj_across_cut
  no_x_side_leaf_adj_y_of_degree_ge_three from
  D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeBranches

-- A y-side incidence at the x-side root makes the chord from x to its own leaf impossible.
private theorem no_x_own_leaf_adj_of_y_side_incidence_at_root [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) {X : Finset V}
    {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ v, T.degree v ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
      IsBoundedTreeOn G k Y R → #Y ≤ #X)
    {w : V} (hw : w ∉ X) {x y : (↑X : Type _)} (hyw : G.Adj y.val w)
    (hxy : T.Adj x y) {i j : BranchIndex T x y} (hi : branchHead i = y) (hj : branchHead j = x)
    {a b : (↑X : Type _)} (ha : T.degree a = 1) (hb : T.degree b = 1)
    (hai : a ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i))
    (hbj : b ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j))
    (hac : G.Adj a.val (branchRoot j).val.val) :
    ¬ G.Adj b.val x.val := by
  intro hbx
  obtain ⟨ha', _⟩ := mem_branchVertices.mp hai
  obtain ⟨hb', hbC⟩ := mem_branchVertices.mp hbj
  let c := (branchRoot j).val
  have hc' := (branchRoot j).property
  have hcx : c ≠ x := hc'.1
  have hcy : c ≠ y := hc'.2
  have hcj : c ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j) :=
    mem_branchVertices.mpr ⟨hc', rfl⟩
  let D := T.deleteEdges {s(y, x)}
  have hya : D.Reachable y a :=
    hi ▸ branch_reachable_after_central_cut hT.2.1 hxy.symm i hai
  have hxj {v : (↑X : Type _)} (hv : v ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j)) :
      D.Reachable x v := hj ▸ branch_reachable_after_central_cut hT.2.1 hxy.symm j hv
  have hs₁ := not_reachable_across_tree_cut hT.2.1 hxy.symm hya (hxj hcj)
  have hab : a ≠ b := fun h => not_reachable_across_tree_cut hT.2.1 hxy.symm hya
    (hxj hbj) (h ▸ Reachable.rfl)
  have hac' : a ≠ c := fun h => hs₁ (h ▸ Reachable.rfl)
  let R := D ⊔ edge a c
  have hR : R.IsTree := isTree_swap_across_cut hT.2.1 hs₁
  have hxc : T.Adj x c := hj ▸ branchHead_adj_root j
  have hxcR : R.Adj x c :=
    Or.inl (deleteEdges_adj.mpr ⟨hxc, by simp [hxy.ne, hcy]⟩)
  let E := R.deleteEdges {s(x, c)}
  -- The path from the root to its leaf lies entirely inside the branch.
  let f : T.induce (awayFromEdge x y) →g E :=
    ⟨Subtype.val, fun {u v} huv => deleteEdges_adj.mpr
      ⟨Or.inl (deleteEdges_adj.mpr ⟨huv, by
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (h | h)
        · exact u.property.2 h.1
        · exact u.property.1 h.1⟩), by
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (h | h)
        · exact u.property.1 h.1
        · exact v.property.1 h.2⟩⟩
  have hcb : E.Reachable c b :=
    ((branchComponentEquiv hT.2.1 hxy j).reachable_of_mem_supp rfl hbC).map f
  have hs₂ : ¬ E.Reachable x b :=
    not_reachable_across_tree_cut hR hxcR Reachable.rfl hcb
  let Q := E ⊔ edge x b
  let S := Q.map Function.Embedding.some ⊔ edge none (some y)
  let H := G.induce (X : Set V)
  have hRG : R ≤ H := sup_le ((deleteEdges_le _).trans hT.1)
    ((edge_le_iff (G := H)).mpr (Or.inr hac))
  have hQG : Q ≤ H := sup_le ((deleteEdges_le _).trans hRG)
    ((edge_le_iff (G := H)).mpr (Or.inr hbx.symm))
  have hmap : Q.map Function.Embedding.some ≤ G.comap (extendCarrier hw) :=
    (map_le_iff_le_comap (f := Function.Embedding.some)).mpr (fun _ _ h => hQG h)
  apply maximal_tree_no_extension hw hmax
  refine ⟨S, attach_le hmap hyw.symm, isTree_attach Q (isTree_swap_across_cut hR hs₂) y, ?_⟩
  have hdegree (v : (↑X : Type _)) :
      S.degree (some v) + (if v = x then 1 else 0) =
        T.degree v + (if v = a ∨ v = b then 1 else 0) := by
    have h₁ := degree_swap_across_cut hxy.symm hs₁ v
    have h₂ := degree_swap_across_cut hxcR hs₂ v
    have h₃ := degree_attach_some Q y v
    change R.degree v + _ = _ at h₁
    change Q.degree v + _ = R.degree v + _ at h₂
    change S.degree (some v) = _ at h₃
    by_cases hvx : v = x
    · subst v
      simp [hxy.ne, ha'.1.symm, hb'.1.symm, hcx.symm] at h₁ h₂ h₃ ⊢
      omega
    by_cases hvy : v = y
    · subst v
      simp [hxy.ne.symm, ha'.2.symm, hb'.2.symm, hcy.symm] at h₁ h₂ h₃ ⊢
      omega
    by_cases hvc : v = c
    · subst v
      simp [hcx, hcy, hac'.symm] at h₁ h₂ h₃ ⊢
      omega
    simp [hvx, hvy, hvc] at h₁ h₂ h₃ ⊢
    by_cases hva : v = a
    · subst v
      simp [hab] at h₁ h₂ ⊢
      omega
    · simp [hva] at h₁ ⊢
      omega
  have hsmall (v : (↑X : Type _)) (hv : v = a ∨ v = b) : S.degree (some v) ≤ 2 := by
    rcases hv with hv | hv
    · rw [hv]
      simpa [ha'.1, ha] using (hdegree a).le
    · rw [hv]
      simpa [hb'.1, hb] using (hdegree b).le
  have hstable (v : (↑X : Type _)) (hv : ¬ (v = a ∨ v = b)) :
      S.degree (some v) ≤ T.degree v := by
    have h := hdegree v
    simp [hv] at h
    omega
  have hcap (v : (↑X : Type _)) : S.degree (some v) ≤ k := by
    by_cases hv : v = a ∨ v = b
    · exact (hsmall v hv).trans hk
    · exact (hstable v hv).trans (hdeg v)
  have hsum {v z : (↑X : Type _)} (hvz : Q.Adj v z) :
      S.degree (some v) + S.degree (some z) ≤ k + 2 := by
    apply degree_sum_le_after_leaf_exchange hT.2.2 (fun v => v = a ∨ v = b)
      hcap hsmall hstable
    rcases hvz with hvz | hvz
    · rcases (deleteEdges_adj.mp hvz).1 with hvz | hvz
      · exact Or.inl (deleteEdges_adj.mp hvz).1
      · rcases ((edge_adj ..).mp hvz).1 with h | h
        · exact Or.inr (Or.inl (Or.inl h.1))
        · exact Or.inr (Or.inr (Or.inl h.2))
    · rcases ((edge_adj ..).mp hvz).1 with h | h
      · exact Or.inr (Or.inr (Or.inr h.2))
      · exact Or.inr (Or.inl (Or.inr h.1))
  have hnone : S.degree none = 1 := degree_attach_none Q y
  rintro (_ | v) (_ | z) hvz
  · exact (hvz.ne rfl).elim
  · have := hcap z
    omega
  · have := hcap v
    omega
  · apply hsum
    rcases hvz with hvz | hvz
    · exact liftOld_adj_some.mp hvz
    · simp [edge_adj] at hvz

private theorem x_side_branch_unique_of_degree_two [Fintype V] {T : SimpleGraph V}
    {x y : V} (hxy : T.Adj x y) (hx : T.degree x = 2) {i j : BranchIndex T x y}
    (hi : branchHead i = x) (hj : branchHead j = x) : i = j := by
  let _ : DecidableEq V := Classical.decEq _
  have hc : #((T.neighborFinset x).erase y) ≤ 1 := by
    rw [Finset.card_erase_of_mem ((T.mem_neighborFinset x y).mpr hxy),
      card_neighborFinset_eq_degree, hx]
  rcases i with a | a
  · rcases j with b | b
    · exact congrArg Sum.inl (Subtype.ext (Finset.card_le_one_iff.mp hc a.property b.property))
    · exact (hxy.ne hj.symm).elim
  · exact (hxy.ne hi.symm).elim

-- The selected leaves contribute at most k + 1 incidences at the two heads.
-- If the unique x-side root has multiple incidences, x contributes none.
private theorem branch_leaves_head_incidence [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {X : Finset V} {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ v, T.degree v ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
      IsBoundedTreeOn G k Y R → #Y ≤ #X)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {w : V} (hw : w ∉ X) {x y : (↑X : Type _)} (hyw : G.Adj y.val w)
    (hxy : T.Adj x y) (htight : T.degree x + T.degree y = k + 2)
    (u : BranchIndex T x y → (↑X : Type _)) (hu : Function.Injective u)
    (hbranch : ∀ i, u i ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i) ∧
      T.degree (u i) = 1) :
    let U := Finset.univ.image (fun i => (u i).val)
    let m (v : (↑X : Type _)) := #(U.filter fun a => G.Adj v.val a)
    #U = k ∧ m x + m y ≤ k + 1 ∧
      ∀ (j : BranchIndex T x y), branchHead j = x → T.degree x = 2 →
        2 ≤ m (branchRoot j).val → m x = 0 ∧ m x + m y ≤ k := by
  intro U m
  have hUc : #U = k := by
    change #(Finset.univ.image (Subtype.val ∘ u)) = k
    rw [Finset.card_image_of_injective _ (Subtype.val_injective.comp hu), Finset.card_univ,
      card_branchIndex_of_tight hxy htight]
  have hx₂ : 2 ≤ T.degree x := by
    have := hdeg y
    omega
  have hk : 2 ≤ k := hx₂.trans (hdeg x)
  have hSource {v : V} (hv : v ∈ U) : ∃ i, (u i).val = v := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
    exact ⟨i, hi⟩
  have hxSide (i : BranchIndex T x y) (hi : G.Adj x.val (u i).val) : branchHead i = x := by
    rcases branchHead_eq_or i with h | h
    · exact h
    · exact (no_y_side_leaf_adj_x hk hT hdeg hmax hw hyw hxy h
        (hbranch i).2 (hbranch i).1 hi.symm).elim
  have hyCount : m y ≤ k := (Finset.card_filter_le _ _).trans_eq hUc
  refine ⟨hUc, ?_, ?_⟩
  · by_cases hx : T.degree x = 2
    · have hxCount : m x ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro a ha b hb
        obtain ⟨haU, hxa⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbU, hxb⟩ := Finset.mem_filter.mp hb
        obtain ⟨i, rfl⟩ := hSource haU
        obtain ⟨j, rfl⟩ := hSource hbU
        have hij := x_side_branch_unique_of_degree_two hxy hx (hxSide i hxa) (hxSide j hxb)
        rw [hij]
      omega
    · have hd : Disjoint (U.filter fun a => G.Adj x.val a) (U.filter fun a => G.Adj y.val a) := by
        apply Finset.disjoint_left.mpr
        intro a hxa hya
        obtain ⟨haU, hxa⟩ := Finset.mem_filter.mp hxa
        obtain ⟨i, rfl⟩ := hSource haU
        exact no_x_side_leaf_adj_y_of_degree_ge_three hk hT hdeg hmin hxy (by omega)
          (hxSide i hxa) (hbranch i).2 (hbranch i).1 (Finset.mem_filter.mp hya).2.symm
      have hsub : (U.filter fun a => G.Adj x.val a) ∪ (U.filter fun a => G.Adj y.val a) ⊆ U :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd, hUc] at hcard
      exact hcard.trans (Nat.le_succ k)
  · intro j hj hx hroot
    let c := (branchRoot j).val
    obtain ⟨i, hi, hic⟩ : ∃ i, branchHead i = y ∧ G.Adj (u i).val c.val := by
      by_contra! hno
      have hcount : m c ≤ 1 := by
        apply Finset.card_le_one_iff.mpr
        intro a b ha hb
        have hOwn {a : V} (ha : a ∈ U.filter fun a => G.Adj c.val a) : a = (u j).val := by
          obtain ⟨haU, hca⟩ := Finset.mem_filter.mp ha
          obtain ⟨i, rfl⟩ := hSource haU
          rcases branchHead_eq_or i with hi | hi
          · rw [x_side_branch_unique_of_degree_two hxy hx hi hj]
          · exact (hno i hi hca.symm).elim
        exact (hOwn ha).trans (hOwn hb).symm
      exact (not_le_of_gt hroot) hcount
    have hno := no_x_own_leaf_adj_of_y_side_incidence_at_root hk hT hdeg hmax hw hyw hxy hi hj
      (hbranch i).2 (hbranch j).2 (hbranch i).1 (hbranch j).1 hic
    have hxCount : m x = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨haU, hxa⟩ := Finset.mem_filter.mp ha
      obtain ⟨i, rfl⟩ := hSource haU
      rw [x_side_branch_unique_of_degree_two hxy hx (hxSide i hxa) hj] at hxa
      exact hno hxa.symm
    exact ⟨hxCount, by simpa [hxCount] using hyCount⟩

-- A walk stays available when the deleted edge is in a different component.
private theorem reachable_delete_edge_of_not_reachable {T : SimpleGraph V} {u v a z : V}
    (huv : T.Reachable u v) (hua : ¬ T.Reachable u a) :
    (T.deleteEdges {s(a, z)}).Reachable u v := by
  obtain ⟨p⟩ := huv
  exact reachable_deleteEdges_iff_exists_walk.mpr
    ⟨p, fun he => hua ⟨p.takeUntil a (p.fst_mem_support_of_mem_edges he)⟩⟩

-- A selected leaf on the parent side can reattach the child. This also applies
-- to edges in an off-path subtree when the selected leaf lies outside it.
private theorem degree_eq_two_of_leaf_adj_to_child [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {X : Finset V} {T : SimpleGraph (↑X : Type _)}
    (hT : IsBoundedTreeOn G k X T) (hdeg : ∀ v, T.degree v ≤ k)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {a z u : (↑X : Type _)} (haz : T.Adj a z) (hua : u ≠ a) (hu : T.degree u = 1)
    (huz : G.Adj u.val z.val)
    (houtside : ¬ (T.deleteEdges {s(a, z)}).Reachable z u) :
    T.degree a = 2 := by
  have hreach := (reaches_cut_endpoint hT.2.1 a z u).resolve_right
    (fun h => houtside h.symm)
  have hd := degree_delete_edge T haz a
  simp only [true_or, ite_true] at hd
  have hpos := hreach.degree_pos_right hua
  exact degree_eq_two_of_leaf_adj_across_cut hk hT hdeg hmin haz (by omega) hu huz
    (fun h => houtside h.symm)

private theorem branch_outside_reachable_after_stem_cut [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} (hxy : T.Adj x y) (j : BranchIndex T x y) {u : V}
    (hu : u ∉ branchVertices (branchComponentEquiv hT hxy j)) :
    (T.deleteEdges {s(branchHead j, (branchRoot j).val)}).Reachable (branchHead j) u := by
  have hc : (branchRoot j).val ∈ branchVertices (branchComponentEquiv hT hxy j) :=
    mem_branchVertices.mpr ⟨(branchRoot j).property, rfl⟩
  rcases reaches_cut_endpoint hT (branchHead j) (branchRoot j).val u with h | h
  · exact h.symm
  · exact (not_reachable_across_branch_stem hT hxy j hc hu h.symm).elim

private theorem branch_predecessor_reaches_external_leaf [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} (hxy : T.Adj x y) (j : BranchIndex T x y)
    {a z u : V} (haj : a ∈ branchVertices (branchComponentEquiv hT hxy j))
    (hzj : z ∈ branchVertices (branchComponentEquiv hT hxy j))
    (hu : u ∉ branchVertices (branchComponentEquiv hT hxy j))
    (hprefix : (T.deleteEdges {s(a, z)}).Reachable (branchRoot j).val a) :
    (T.deleteEdges {s(a, z)}).Reachable a u := by
  let D := T.deleteEdges {s(a, z)}
  have hhead : branchHead j ≠ a := by
    obtain ⟨ha, _⟩ := mem_branchVertices.mp haj
    rcases branchHead_eq_or j with h | h
    · rw [h]
      exact ha.1.symm
    · rw [h]
      exact ha.2.symm
  have hhead' : branchHead j ≠ z := by
    obtain ⟨hz, _⟩ := mem_branchVertices.mp hzj
    rcases branchHead_eq_or j with h | h
    · rw [h]
      exact hz.1.symm
    · rw [h]
      exact hz.2.symm
  have hstem : D.Adj (branchHead j) (branchRoot j).val := deleteEdges_adj.mpr
    ⟨branchHead_adj_root j, fun h => (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h)).elim
      (fun h => hhead h.1) (fun h => hhead' h.1)⟩
  have hout := (branch_outside_reachable_after_stem_cut hT hxy j hu).symm
  have hsep := not_reachable_across_branch_stem hT hxy j haj hu
  have houter : D.Reachable u (branchHead j) :=
    (reachable_delete_edge_of_not_reachable (z := z) hout (fun h => hsep h.symm)).mono
      (deleteEdges_mono (deleteEdges_le _))
  exact hprefix.symm.trans (hstem.reachable.symm.trans houter.symm)

-- The path pieces on each side of az survive deletion of az.
private theorem path_pieces_reachable_after_cut {T : SimpleGraph V} {r a z u : V}
    (haz : T.Adj a z) (p : T.Walk r a) (q : T.Walk z u)
    (hp : (p.append (Walk.cons haz q)).IsPath) :
    (T.deleteEdges {s(a, z)}).Reachable r a ∧ (T.deleteEdges {s(a, z)}).Reachable z u := by
  have hn := hp.isTrail.edges_nodup
  rw [Walk.edges_append, Walk.edges_cons, List.nodup_append, List.nodup_cons] at hn
  exact ⟨reachable_deleteEdges_iff_exists_walk.mpr
    ⟨p, fun he => hn.2.2 _ he _ List.mem_cons_self rfl⟩,
    reachable_deleteEdges_iff_exists_walk.mpr ⟨q, hn.2.1.1⟩⟩

-- The predecessor on a chosen branch path has degree two at an external incidence.
private theorem branch_predecessor_degree_eq_two [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {X : Finset V} {T : SimpleGraph (↑X : Type _)}
    (hT : IsBoundedTreeOn G k X T) (hdeg : ∀ v, T.degree v ≤ k)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {x y : (↑X : Type _)} (hxy : T.Adj x y)
    (u : BranchIndex T x y → (↑X : Type _))
    (hu : ∀ i, u i ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i) ∧
      T.degree (u i) = 1)
    {i j : BranchIndex T x y} (hij : i ≠ j)
    {a z : (↑X : Type _)} (haz : T.Adj a z)
    (haj : a ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j))
    (hzj : z ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j))
    (p : T.Walk (branchRoot j).val a) (q : T.Walk z (u j))
    (hp : (p.append (Walk.cons haz q)).IsPath)
    (huz : G.Adj (u i).val z.val) :
    T.degree a = 2 := by
  have hui : u i ∉ branchVertices (branchComponentEquiv hT.2.1 hxy j) := by
    intro h
    obtain ⟨hv, _⟩ := mem_branchVertices.mp h
    obtain ⟨b, _, hb⟩ := existsUnique_branch_of_ne hT.2.1 hxy hv.1 hv.2
    exact hij ((hb i (hu i).1).trans (hb j h).symm)
  have hprefix := (path_pieces_reachable_after_cut haz p q hp).1
  have hne : u i ≠ a := fun h => hui (by rwa [h])
  have hreach := branch_predecessor_reaches_external_leaf hT.2.1 hxy j haj hzj hui hprefix
  exact degree_eq_two_of_leaf_adj_to_child hk hT hdeg hmin haz hne (hu i).2 huz
    (fun h => not_reachable_across_tree_cut hT.2.1 haz hreach Reachable.rfl h.symm)

-- Unique paths preserve reachability when both cuts leave the endpoints connected.
private theorem reachable_after_two_tree_cuts {T : SimpleGraph V} (hT : T.IsTree)
    {E F : Set (Sym2 V)} {u v : V} (hE : (T.deleteEdges E).Reachable u v)
    (hF : (T.deleteEdges F).Reachable u v) :
    ((T.deleteEdges E).deleteEdges F).Reachable u v := by
  obtain ⟨p, hp⟩ := hE.exists_isPath
  obtain ⟨q, hq⟩ := hF.exists_isPath
  have heq := (hT.existsUnique_path u v).unique (hp.mapLe (deleteEdges_le E))
    (hq.mapLe (deleteEdges_le F))
  refine ⟨p.transfer _ fun e he => ?_⟩
  have he' : e ∈ q.edges := by
    rw [← q.edges_mapLe_eq_edges (deleteEdges_le F), ← heq, p.edges_mapLe_eq_edges]
    exact he
  rw [edgeSet_deleteEdges]
  have heF : e ∈ T.edgeSet \ F := by
    simpa only [edgeSet_deleteEdges] using q.edges_subset_edgeSet he'
  exact ⟨p.edges_subset_edgeSet he, heF.2⟩

-- Replace az first. The former stem then separates the prefix from the exterior,
-- which already reaches the suffix through the first incidence.
private theorem no_two_leaf_incidences_across_nested_cuts [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) {X : Finset V}
    {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ v, T.degree v ≤ k)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {h c a z u t : (↑X : Type _)} (haz : T.Adj a z)
    (hstem : (T.deleteEdges {s(a, z)}).Adj h c)
    (hh : 3 ≤ T.degree h ∨
      (∃ w ∉ X, G.Adj h.val w) ∧
        (∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
          IsBoundedTreeOn G k Y R → #Y ≤ #X))
    (hu : T.degree u = 1) (ht : T.degree t = 1)
    (hut : u ≠ t) (huh : u ≠ h) (hth : t ≠ h)
    (huz : G.Adj u.val z.val) (hta : G.Adj t.val a.val)
    (hprefix : (T.deleteEdges {s(a, z)}).Reachable c a)
    (hinside : (T.deleteEdges {s(h, c)}).Reachable c a)
    (houtside : (T.deleteEdges {s(h, c)}).Reachable h u)
    (hsecond : (T.deleteEdges {s(h, c)}).Reachable h t ∨
      (T.deleteEdges {s(a, z)}).Reachable z t) : False := by
  let D := T.deleteEdges {s(a, z)}
  let R := D ⊔ edge u z
  let E := R.deleteEdges {s(h, c)}
  let Q := E ⊔ edge t a
  have hhc : T.Adj h c := (deleteEdges_adj.mp hstem).1
  have hkeep {v w : (↑X : Type _)} (hv : (D.deleteEdges {s(h, c)}).Reachable v w) :
      E.Reachable v w := hv.mono (deleteEdges_mono le_sup_left)
  have hout {v : (↑X : Type _)} (hv : (T.deleteEdges {s(h, c)}).Reachable h v) :
      (D.deleteEdges {s(h, c)}).Reachable h v := by
    have hsep := not_reachable_across_tree_cut hT.2.1 hhc Reachable.rfl hinside
    simpa only [D, deleteEdges_deleteEdges, Set.union_comm] using
      reachable_delete_edge_of_not_reachable (z := z) hv hsep
  have hhu : D.Reachable h u := (hout houtside).mono (deleteEdges_le _)
  have hha : D.Reachable h a := hstem.reachable.trans hprefix
  have hsep₁ := not_reachable_across_tree_cut hT.2.1 haz (hha.symm.trans hhu) Reachable.rfl
  have hR := isTree_swap_across_cut hT.2.1 hsep₁
  have hstemR : R.Adj h c := Or.inl hstem
  have huz' : u ≠ z := fun h => hsep₁ (h ▸ Reachable.rfl)
  have hnew : E.Adj u z := by
    have he : R.Adj u z := Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, huz'⟩)
    refine deleteEdges_adj.mpr ⟨he, ?_⟩
    intro he
    exact hsep₁ (((Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he)).elim
      (fun he => (he.1.symm ▸ he.2.symm ▸ hstem : D.Adj u z))
      (fun he => (he.1.symm ▸ he.2.symm ▸ hstem.symm : D.Adj u z))).reachable)
  have hht : E.Reachable h t := by
    rcases hsecond with ht | ht
    · exact hkeep (hout ht)
    · have hzh := not_reachable_across_tree_cut hT.2.1 haz hha.symm Reachable.rfl
      have hzt : E.Reachable z t :=
        hkeep (reachable_delete_edge_of_not_reachable (z := c) ht (fun he => hzh he.symm))
      exact (hkeep (hout houtside)).trans (hnew.reachable.trans hzt)
  have hca : E.Reachable c a :=
    hkeep (reachable_after_two_tree_cuts hT.2.1 hprefix hinside)
  have hsep₂ := not_reachable_across_tree_cut hR hstemR hht hca
  have hQ := isTree_swap_across_cut hR hsep₂
  have huc : u ≠ c := fun he =>
    not_reachable_across_tree_cut hT.2.1 hhc houtside Reachable.rfl (he ▸ Reachable.rfl)
  have htc : t ≠ c := fun he =>
    hsep₂ (show E.Reachable t a by rwa [he])
  have hta' : t ≠ a := fun he => hsep₂ (he ▸ Reachable.rfl)
  have indicator (v l r : (↑X : Type _)) (hlr : l ≠ r) (d : Decidable (v = l ∨ v = r)) :
      @ite ℕ (v = l ∨ v = r) d 1 0 =
        (if v = l then 1 else 0) + (if v = r then 1 else 0 : ℕ) := by
    by_cases hv : v = l
    · subst v
      simp [hlr]
    · simp [hv]
  have hdegree (v : (↑X : Type _)) :
      Q.degree v + (if v = h then 1 else 0) + (if v = c then 1 else 0) =
        T.degree v + (if v = u then 1 else 0) + (if v = t then 1 else 0) := by
    have h₁ := degree_swap_across_cut haz hsep₁ v
    have h₂ := degree_swap_across_cut hstemR hsep₂ v
    change R.degree v + _ = _ at h₁
    change Q.degree v + _ = R.degree v + _ at h₂
    rw [indicator v a z haz.ne, indicator v u z huz'] at h₁
    rw [indicator v h c hhc.ne, indicator v t a hta'] at h₂
    omega
  have huQ : Q.degree u = 2 := by simpa [huh, huc, hu, hut] using hdegree u
  have htQ : Q.degree t = 2 := by simpa [hth, htc, ht, hut.symm] using hdegree t
  have hAdj {v w : (↑X : Type _)} (hv : Q.Adj v w) :
      T.Adj v w ∨ (v = u ∨ v = t) ∨ (w = u ∨ w = t) := by
    rcases hv with hv | hv
    · rcases (deleteEdges_adj.mp hv).1 with hv | hv
      · exact Or.inl (deleteEdges_adj.mp hv).1
      · rcases ((edge_adj ..).mp hv).1 with he | he
        · exact Or.inr (Or.inl (Or.inl he.1))
        · exact Or.inr (Or.inr (Or.inl he.2))
    · rcases ((edge_adj ..).mp hv).1 with he | he
      · exact Or.inr (Or.inl (Or.inr he.1))
      · exact Or.inr (Or.inr (Or.inr he.2))
  have hRG : R ≤ G.induce (X : Set V) := sup_le ((deleteEdges_le _).trans hT.1)
    ((edge_le_iff (G := G.induce (X : Set V))).mpr (Or.inr huz))
  have hQG : Q ≤ G.induce (X : Set V) := sup_le ((deleteEdges_le _).trans hRG)
    ((edge_le_iff (G := G.induce (X : Set V))).mpr (Or.inr hta))
  have hcap (d : (↑X : Type _) → ℕ) (hsmall : ∀ v, v = u ∨ v = t → d v ≤ 2)
      (hstable : ∀ v, ¬ (v = u ∨ v = t) → d v ≤ T.degree v) (v : (↑X : Type _)) :
      d v ≤ k := by
    by_cases hv : v = u ∨ v = t
    · exact (hsmall v hv).trans hk
    · exact (hstable v hv).trans (hdeg v)
  rcases hh with hh | ⟨⟨w, hw, hhw⟩, hmax⟩
  · have hsmall (v : (↑X : Type _)) (hv : v = u ∨ v = t) : Q.degree v ≤ 2 :=
      hv.elim (fun hv => hv ▸ huQ.le) (fun hv => hv ▸ htQ.le)
    have hstable (v : (↑X : Type _)) (hv : ¬ (v = u ∨ v = t)) : Q.degree v ≤ T.degree v := by
      have he := hdegree v
      simp only [not_or.mp hv, ite_false, Nat.add_zero] at he
      omega
    have hbound : AdjacentDegreeBound k Q := fun _ _ hv =>
      degree_sum_le_after_leaf_exchange hT.2.2 (fun v => v = u ∨ v = t)
        (hcap _ hsmall hstable) hsmall hstable (hAdj hv)
    have hhQ : 2 ≤ Q.degree h := by
      have he := hdegree h
      simp [hhc.ne, huh.symm, hth.symm] at he
      omega
    have hsub : leaves Q ⊆ insert c (((leaves T).erase u).erase t) := by
      intro v hv
      have hvQ := (Finset.mem_filter.mp hv).2
      by_cases hvc : v = c
      · exact Finset.mem_insert.mpr (Or.inl hvc)
      have hvh : v ≠ h := fun he => by rw [he] at hvQ; omega
      have hvu : v ≠ u := fun he => by rw [he, huQ] at hvQ; omega
      have hvt : v ≠ t := fun he => by rw [he, htQ] at hvQ; omega
      have hvT : T.degree v = 1 := by simpa [hvh, hvc, hvu, hvt, hvQ] using (hdegree v).symm
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr
        ⟨hvt, Finset.mem_erase.mpr ⟨hvu, by simp [hvT]⟩⟩))
    have huT : u ∈ leaves T := by simp [hu]
    have htT : t ∈ (leaves T).erase u := by simp [hut.symm, ht]
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_erase_of_mem htT, Finset.card_erase_of_mem huT] at hcard
    have htwo : 2 ≤ #(leaves T) :=
      Finset.one_lt_card.mpr ⟨u, huT, t, (Finset.mem_erase.mp htT).2, hut⟩
    have hminQ := hmin Q ⟨hQG, hQ, hbound⟩
    omega
  · let S := Q.map Function.Embedding.some ⊔ edge none (some h)
    have hmap : Q.map Function.Embedding.some ≤ G.comap (extendCarrier hw) :=
      (map_le_iff_le_comap (f := Function.Embedding.some)).mpr (fun _ _ he => hQG he)
    apply maximal_tree_no_extension hw hmax
    refine ⟨S, attach_le hmap hhw.symm, isTree_attach Q hQ h, ?_⟩
    have hdegS (v : (↑X : Type _)) :
        S.degree (some v) + (if v = c then 1 else 0) =
          T.degree v + (if v = u then 1 else 0) + (if v = t then 1 else 0) := by
      change (Q.map Function.Embedding.some ⊔ edge none (some h)).degree (some v) + _ = _
      rw [degree_attach_some]
      have he := hdegree v
      by_cases hv : v = h <;> simpa [hv, Nat.add_assoc] using he
    have hsmall (v : (↑X : Type _)) (hv : v = u ∨ v = t) : S.degree (some v) ≤ 2 := by
      rcases hv with hv | hv
      · rw [hv]
        simpa [huc, hu, hut] using (hdegS u).le
      · rw [hv]
        simpa [htc, ht, hut.symm] using (hdegS t).le
    have hstable (v : (↑X : Type _)) (hv : ¬ (v = u ∨ v = t)) :
        S.degree (some v) ≤ T.degree v := by
      have he := hdegS v
      simp only [not_or.mp hv, ite_false, Nat.add_zero] at he
      omega
    have hnone : S.degree none = 1 := degree_attach_none Q h
    rintro (_ | v) (_ | w) hvw
    · exact (hvw.ne rfl).elim
    · have := hcap _ hsmall hstable w
      omega
    · have := hcap _ hsmall hstable v
      omega
    · apply degree_sum_le_after_leaf_exchange hT.2.2 (fun v => v = u ∨ v = t)
        (hcap _ hsmall hstable) hsmall hstable
      apply hAdj
      rcases hvw with hvw | hvw
      · exact liftOld_adj_some.mp hvw
      · simp [edge_adj] at hvw

-- Use the stem at y or at a branching x. When x has degree two, its unique
-- branch instead detaches at yx, so the same outside edge compensates the cut.
private theorem no_two_branch_predecessor_incidences [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) {X : Finset V}
    {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ v, T.degree v ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
      IsBoundedTreeOn G k Y R → #Y ≤ #X)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {w : V} (hw : w ∉ X) {x y : (↑X : Type _)} (hyw : G.Adj y.val w)
    (hxy : T.Adj x y) (htight : T.degree x + T.degree y = k + 2)
    (u : BranchIndex T x y → (↑X : Type _)) (hu : Function.Injective u)
    (hbranch : ∀ i, u i ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i) ∧
      T.degree (u i) = 1)
    {i j t : BranchIndex T x y} (hij : i ≠ j) (hit : i ≠ t)
    {a z : (↑X : Type _)} (haz : T.Adj a z)
    (haj : a ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j))
    (hzj : z ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j))
    (p : T.Walk (branchRoot j).val a) (q : T.Walk z (u j))
    (hp : (p.append (Walk.cons haz q)).IsPath)
    (huz : G.Adj (u i).val z.val) : ¬ G.Adj (u t).val a.val := by
  intro hta
  let B := branchVertices (branchComponentEquiv hT.2.1 hxy j)
  let r := (branchRoot j).val
  let D := T.deleteEdges {s(a, z)}
  obtain ⟨hprefix, hsuffix⟩ := path_pieces_reachable_after_cut haz p q hp
  have hout {b : BranchIndex T x y} (hb : b ≠ j) : u b ∉ B := by
    intro hb'
    obtain ⟨hv, _⟩ := mem_branchVertices.mp hb'
    obtain ⟨l, _, hl⟩ := existsUnique_branch_of_ne hT.2.1 hxy hv.1 hv.2
    exact hb ((hl b (hbranch b).1).trans (hl j hb').symm)
  have survives {h c : (↑X : Type _)} (he : T.Adj h c) (hha : h ≠ a) (hhz : h ≠ z) :
      D.Adj h c := deleteEdges_adj.mpr
    ⟨he, fun hs => (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hs)).elim
      (fun he => hha he.1) (fun he => hhz he.1)⟩
  obtain ⟨ha, haC⟩ := mem_branchVertices.mp haj
  obtain ⟨hz, _⟩ := mem_branchVertices.mp hzj
  have hleaf (b : BranchIndex T x y) : u b ≠ x ∧ u b ≠ y :=
    (mem_branchVertices.mp (hbranch b).1).choose
  have hstemX (hj : branchHead j = x) : D.Adj x r :=
    survives (hj ▸ branchHead_adj_root j) ha.1.symm hz.1.symm
  have exchange {h c : (↑X : Type _)} (hstem : D.Adj h c)
      (hh : 3 ≤ T.degree h ∨ ∃ w ∉ X, G.Adj h.val w)
      (hih : u i ≠ h) (hth : u t ≠ h) (hp : D.Reachable c a)
      (hinside : (T.deleteEdges {s(h, c)}).Reachable c a)
      (houtside : ∀ {b : BranchIndex T x y}, b ≠ j →
        (T.deleteEdges {s(h, c)}).Reachable h (u b)) : False := by
    apply no_two_leaf_incidences_across_nested_cuts hk hT hdeg hmin haz hstem
      (hh.imp id (fun h => ⟨h, hmax⟩))
      (hbranch i).2 (hbranch t).2 (fun h => hit (hu h)) hih hth huz hta hp hinside
      (houtside hij)
    by_cases htj : t = j
    · exact Or.inr (by simpa [htj] using hsuffix)
    · exact Or.inl (houtside htj)
  by_cases hspecial : branchHead j = x ∧ T.degree x = 2
  · have honY {b : BranchIndex T x y} (hb : b ≠ j) : branchHead b = y := by
      exact (branchHead_eq_or b).resolve_left fun hbx =>
        hb (x_side_branch_unique_of_degree_two hxy hspecial.2 hbx hspecial.1)
    refine exchange (h := y) (c := x) (survives hxy.symm ha.2.symm hz.2.symm)
      (Or.inr ⟨w, hw, hyw⟩) (hleaf i).2 (hleaf t).2
      ((hstemX hspecial.1).reachable.trans hprefix) ?_ ?_
    · simpa only [hspecial.1] using branch_reachable_after_central_cut hT.2.1 hxy.symm j haj
    · intro b hb
      simpa only [honY hb] using
        branch_reachable_after_central_cut hT.2.1 hxy.symm b (hbranch b).1
  · let h := branchHead j
    have hh : 3 ≤ T.degree h ∨ ∃ w ∉ X, G.Adj h.val w := by
      rcases branchHead_eq_or j with hj | hj
      · have hx : 2 ≤ T.degree x := by have := hdeg y; omega
        have hne : T.degree x ≠ 2 := fun he => hspecial ⟨hj, he⟩
        left
        change 3 ≤ T.degree (branchHead j)
        rw [hj]
        omega
      · exact Or.inr ⟨w, hw, by simpa only [h, hj] using hyw⟩
    have hne {v : (↑X : Type _)} (hv : v ≠ x ∧ v ≠ y) : v ≠ h := by
      rcases branchHead_eq_or j with hj | hj
      · simpa only [h, hj] using hv.1
      · simpa only [h, hj] using hv.2
    let f : T.induce (awayFromEdge x y) →g T.deleteEdges {s(h, r)} :=
      ⟨Subtype.val, fun {v b} hv => deleteEdges_adj.mpr
        ⟨hv, fun he => (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he)).elim
          (fun he => hne v.property he.1) (fun he => hne b.property he.2)⟩⟩
    have hinside : (T.deleteEdges {s(h, r)}).Reachable r a :=
      ((branchComponentEquiv hT.2.1 hxy j).reachable_of_mem_supp rfl haC).map f
    exact exchange (survives (branchHead_adj_root j) (hne ha).symm (hne hz).symm) hh
      (hne (hleaf i)) (hne (hleaf t)) hprefix hinside
      (fun {b} hb => branch_outside_reachable_after_stem_cut hT.2.1 hxy j (hout hb))

-- The stem cut separates the entire off-path subtree from both incidence leaves.
private theorem no_two_off_path_leaf_incidences [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) {X : Finset V}
    {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ v, T.degree v ≤ k)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {s r a z u t : (↑X : Type _)} (hsr : T.Adj s r) (hs : 3 ≤ T.degree s)
    (haz : T.Adj a z) (ha : (T.deleteEdges {s(s, r)}).Reachable r a)
    (hz : (T.deleteEdges {s(s, r)}).Reachable r z)
    (hu : (T.deleteEdges {s(s, r)}).Reachable s u)
    (ht : (T.deleteEdges {s(s, r)}).Reachable s t)
    (hul : T.degree u = 1) (htl : T.degree t = 1) (hut : u ≠ t)
    (hua : G.Adj u.val a.val) (htz : G.Adj t.val z.val) : False := by
  have hus : u ≠ s := fun h => by rw [h] at hul; omega
  have hts : t ≠ s := fun h => by rw [h] at htl; omega
  have hne {v : (↑X : Type _)} (hv : (T.deleteEdges {s(s, r)}).Reachable r v) : s ≠ v :=
    fun h => not_reachable_across_tree_cut hT.2.1 hsr Reachable.rfl hv (h ▸ Reachable.rfl)
  have exchange {a z u t : (↑X : Type _)} (haz : T.Adj a z)
      (ha : (T.deleteEdges {s(s, r)}).Reachable r a)
      (hz : (T.deleteEdges {s(s, r)}).Reachable r z)
      (hprefix : (T.deleteEdges {s(a, z)}).Reachable r a)
      (hu : (T.deleteEdges {s(s, r)}).Reachable s u)
      (ht : (T.deleteEdges {s(s, r)}).Reachable s t)
      (hul : T.degree u = 1) (htl : T.degree t = 1) (hut : u ≠ t)
      (hus : u ≠ s) (hts : t ≠ s)
      (hua : G.Adj u.val a.val) (htz : G.Adj t.val z.val) : False := by
    have hstem : (T.deleteEdges {s(a, z)}).Adj s r := deleteEdges_adj.mpr
      ⟨hsr, fun he => (Sym2.eq_iff.mp he).elim (fun h => hne ha h.1) (fun h => hne hz h.1)⟩
    exact no_two_leaf_incidences_across_nested_cuts hk hT hdeg hmin haz hstem (Or.inl hs)
      htl hul hut.symm hts hus htz hua hprefix ha ht (Or.inl hu)
  rcases reaches_cut_endpoint hT.2.1 a z r with hp | hp
  · exact exchange haz ha hz hp hu ht hul htl hut hus hts hua htz
  · apply exchange haz.symm hz ha _ ht hu htl hul hut.symm hts hus htz hua
    simpa only [Sym2.eq_swap] using hp

-- At an occupied pair, each incidence set is a singleton with the same leaf.
private theorem off_path_adjacent_incidence_le_one [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) {X : Finset V}
    {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ v, T.degree v ≤ k)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    {s r a z : (↑X : Type _)} (hsr : T.Adj s r) (hs : 3 ≤ T.degree s)
    (haz : T.Adj a z) (ha : (T.deleteEdges {s(s, r)}).Reachable r a)
    (hz : (T.deleteEdges {s(s, r)}).Reachable r z) (U : Finset (↑X : Type _))
    (hU : ∀ u ∈ U, T.degree u = 1 ∧ (T.deleteEdges {s(s, r)}).Reachable s u)
    (haOcc : (U.filter fun u => G.Adj u.val a.val).Nonempty)
    (hzOcc : (U.filter fun u => G.Adj u.val z.val).Nonempty) :
    #(U.filter fun u => G.Adj u.val a.val) ≤ 1 ∧
      #(U.filter fun u => G.Adj u.val z.val) ≤ 1 := by
  have same {u t : (↑X : Type _)} (hua : u ∈ U.filter fun u => G.Adj u.val a.val)
      (htz : t ∈ U.filter fun u => G.Adj u.val z.val) : u = t := by
    obtain ⟨hu, hua⟩ := Finset.mem_filter.mp hua
    obtain ⟨ht, htz⟩ := Finset.mem_filter.mp htz
    by_contra hne
    exact no_two_off_path_leaf_incidences hk hT hdeg hmin hsr hs haz ha hz
      (hU u hu).2 (hU t ht).2 (hU u hu).1 (hU t ht).1 hne hua htz
  obtain ⟨u, hu⟩ := haOcc
  obtain ⟨t, ht⟩ := hzOcc
  exact ⟨Finset.card_le_one.mpr (fun _ hv _ hw => (same hv ht).trans (same hw ht).symm),
    Finset.card_le_one.mpr (fun _ hv _ hw => (same hu hv).symm.trans (same hu hw))⟩

end D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension
