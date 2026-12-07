/- GID: D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtremal
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtremal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceCounting]
   utility: none
   digest: A sharp independent degree-sum witness when no bounded spanning tree exists. -/

import D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeIncidenceCounting

/-! # The independent degree-sum witness from an extremal partial tree -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension

open SimpleGraph Finset
open scoped Classical

variable {V : Type*}

noncomputable local instance (priority := 2000) (G : SimpleGraph V) :
    DecidableRel G.Adj := Classical.decRel _

open private degree_delete_edge degree_sup_edge from
  D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension

open private eq_starGraph_of_large_degree exists_extremal_tree extremal_star_witness
  old_neighbors_of_maximal_tree leaves_confined_of_maximal_tree boundary_of_maximal_tree
  no_leaf_chord_of_extremal_tree extremal_path_endpoints from
  D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreePartialTrees

open private isTree_swap_across_cut degree_lt_of_slack_at_tight_edge BranchIndex branchHead
  branchRoot branchHead_eq_or branchHead_adj_root branchComponentEquiv card_branchIndex_of_tight
  branchVertices mem_branchVertices existsUnique_branch_of_ne branch_crossing_iff
  exists_branch_leaves not_reachable_across_branch_stem boundary_incidence_y_branch
  boundary_incidence_x_branch not_reachable_across_tree_cut from
  D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeBranches

open private x_side_branch_unique_of_degree_two branch_leaves_head_incidence
  degree_eq_two_of_leaf_adj_to_child branch_predecessor_degree_eq_two
  no_two_branch_predecessor_incidences from
  D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeIncidenceExchanges

open private cutSubtree mem_cutSubtree cutSubtree_child_subset cutSubtree_sum leafIncidence
  subtreeScore branch_off_path_incidence_bounds path_step path_leaf_mem_cutSubtree
  subtreeScore_ge_one_of_path cutSubtree_eq_branch leafIncidence_image predecessor_incidence_count
  from
  D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeIncidenceCounting

-- The exceptional branch counts x as its first path vertex.
private theorem selected_branch_score [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) {X : Finset V}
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
    (hindep : G.IsIndepSet (((leaves T).image Subtype.val : Finset V) : Set V))
    (j : BranchIndex T x y)
    (hxside : ∀ {i : BranchIndex T x y}, i ≠ j → branchHead i = x → branchHead j = x →
      ∀ v ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j), G.Adj (u i).val v.val →
        ∃ c, T.Adj v c ∧ T.degree v + T.degree c = k + 2) :
    let U := Finset.univ.image u
    let m := leafIncidence G U
    let exceptional := branchHead j = x ∧ T.degree x = 2 ∧ 2 ≤ m (branchRoot j).val
    (if exceptional then 0 else 1) ≤ subtreeScore G T U (branchHead j) (branchRoot j).val := by
  intro U m exceptional
  let h := branchHead j
  let r := (branchRoot j).val
  let B := branchVertices (branchComponentEquiv hT.2.1 hxy j)
  have hk' : 2 ≤ k := by omega
  have hUc : #U = k := by
    rw [Finset.card_image_of_injective _ hu, Finset.card_univ, card_branchIndex_of_tight hxy htight]
  have hbound (v : (↑X : Type _)) : m v ≤ k := (Finset.card_filter_le _ _).trans_eq hUc
  have hcut : cutSubtree T h r = B := cutSubtree_eq_branch hT.2.1 hxy j
  have hrB : r ∈ B := hcut ▸ mem_cutSubtree.mpr Reachable.rfl
  have hout {i : BranchIndex T x y} (hi : i ≠ j) : u i ∉ B := by
    intro h
    obtain ⟨hav, _⟩ := mem_branchVertices.mp h
    obtain ⟨l, _, hl⟩ := existsUnique_branch_of_ne hT.2.1 hxy hav.1 hav.2
    exact hi ((hl i (hbranch i).1).trans (hl j h).symm)
  have hmleaf : m (u j) = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨ha, hadj⟩ := Finset.mem_filter.mp ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hindep (Finset.mem_image.mpr ⟨u i, by simp [(hbranch i).2], rfl⟩)
      (Finset.mem_image.mpr ⟨u j, by simp [(hbranch j).2], rfl⟩) hadj.ne hadj
  have hexternal {v : (↑X : Type _)} (hm : 2 ≤ m v) :
      ∃ i, i ≠ j ∧ G.Adj (u i).val v.val := by
    by_contra! hn
    have hsub : U.filter (fun a => G.Adj a.val v.val) ⊆ {u j} := by
      intro a ha
      obtain ⟨ha, hadj⟩ := Finset.mem_filter.mp ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      have hi : i = j := by by_contra he; exact hn i he hadj
      simp [hi]
    have hc := Finset.card_le_card hsub
    change 2 ≤ #(U.filter fun a => G.Adj a.val v.val) at hm
    simp at hc
    omega
  have hRootLight (hn : ¬ exceptional) : m r ≤ 1 := by
    by_contra! hm
    obtain ⟨i, hi, hadj⟩ := hexternal hm
    rcases branchHead_eq_or j with hj | hj
    · have he := degree_eq_two_of_leaf_adj_to_child hk' hT hdeg hmin
        (branchHead_adj_root j)
        (fun he => ((mem_branchVertices.mp (hbranch i).1).choose).1 (he.trans hj))
        (hbranch i).2 hadj
        (fun he => hout hi (hcut ▸ mem_cutSubtree.mpr he))
      exact hn ⟨hj, hj ▸ he, hm⟩
    · exact (boundary_incidence_y_branch hk' hT hdeg hmax hw hyw hxy htight hi hj
        (hbranch i).2 (hbranch i).1 hrB hadj).1 rfl
  have hleafCut : u j ∈ cutSubtree T h r := by
    rw [hcut]
    exact (hbranch j).1
  obtain ⟨q₀, hq₀⟩ := (mem_cutSubtree.mp hleafCut).exists_isPath
  let q := q₀.mapLe (deleteEdges_le {s(h, r)})
  have hq : q.IsPath := hq₀.mapLe _
  have hqB (i : ℕ) : q.getVert i ∈ B := by
    rw [← hcut]
    exact mem_cutSubtree.mpr (by simpa [q] using (q₀.take i).reachable)
  let R := q.cons (branchHead_adj_root j)
  have hR : R.IsPath := by
    apply (Walk.cons_isPath_iff _ _).mpr
    refine ⟨hq, ?_⟩
    intro hh
    obtain ⟨i, hi, _⟩ := Walk.mem_support_iff_exists_getVert.mp hh
    have hB := (mem_branchVertices.mp (hi ▸ hqB i)).choose
    exact (branchHead_eq_or j).elim hB.1 hB.2
  have hlocal (i : ℕ) (hi : i < q.length) (hm : 2 ≤ m (q.getVert (i + 1))) :
      T.degree (q.getVert i) = 2 ∧ m (q.getVert i) ≤ 1 ∧
        m (q.getVert i) + m (q.getVert (i + 1)) ≤ k := by
    obtain ⟨tail, htail⟩ := path_step hq hi
    obtain ⟨t, ht, hadj, ha, hsum⟩ := predecessor_incidence_count u j
      (fun b c hb hc hadj => no_two_branch_predecessor_incidences hk' hT hdeg hmax hmin
        hw hyw hxy htight u hu hbranch hb hc _ (hqB i) (hqB (i + 1)) _ tail htail hadj) hm
    refine ⟨branch_predecessor_degree_eq_two hk' hT hdeg hmin hxy u hbranch ht
      _ (hqB i) (hqB (i + 1)) _ tail htail hadj, ha, ?_⟩
    change m (q.getVert i) + m (q.getVert (i + 1)) ≤ max 3 #U at hsum
    rwa [hUc, max_eq_right hk] at hsum
  have applyPath {a : (↑X : Type _)} (P : T.Walk a (u j)) (hP : P.IsPath)
      (e : ℕ) (he : e = 1 ∨ e = 2) (hlen : P.length = e + q.length)
      (hshift : ∀ i, P.getVert (e + i) = q.getVert i)
      (hstem : P.getVert (e - 1) = h)
      (hfirst : m (P.getVert 1) ≤ 1)
      (hdegree : e = 2 → T.degree (P.getVert 1) = 2 ∧ m (P.getVert 1) = 0) :
      1 ≤ subtreeScore G T U a (P.getVert 1) := by
    let v := P.getVert
    have hvroot : v e = r := by simpa [v] using hshift 0
    have hprev (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ P.length) :
        T.Adj (v (i - 1)) (v i) := by
      have he : i - 1 + 1 = i := by omega
      simpa [v, he] using P.adj_getVert_succ (i := i - 1) (by omega)
    have hsub (i : ℕ) (hi : e ≤ i) (hin : i ≤ P.length) :
        cutSubtree T (v (i - 1)) (v i) ⊆ B := by
      revert hin
      induction hi with
      | refl =>
        intro _
        simpa only [v, hvroot, hstem, hcut] using (Subset.rfl : B ⊆ B)
      | @step i hi ih =>
        intro hin
        have hne : v (i + 1) ≠ v (i - 1) := by
          intro h
          have := hP.getVert_injOn (x₁ := i + 1) (x₂ := i - 1)
            (by change i + 1 ≤ P.length; omega) (by change i - 1 ≤ P.length; omega) h
          omega
        have hs := cutSubtree_child_subset hT.2.1 (P.adj_getVert_succ (i := i) (by omega)) hne
        simpa using hs.trans (ih (by omega))
    have hp (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ P.length) (hm : 2 ≤ m (v i)) :
        T.degree (v (i - 1)) = 2 ∧ m (v (i - 1)) ≤ 1 ∧ m (v (i - 1)) + m (v i) ≤ k := by
      have hne : i ≠ 1 := by
        intro h
        rw [h] at hm
        exact (not_le_of_gt hm) hfirst
      by_cases hie : i ≤ e
      · have hei : e = 2 := by omega
        have h : i - 1 = 1 := by omega
        rw [h, (hdegree hei).1, (hdegree hei).2, Nat.zero_add]
        exact ⟨rfl, by omega, hbound _⟩
      · let t := i - e - 1
        have hEq : e + t + 1 = i := by dsimp [t]; omega
        have hEq' : e + t = i - 1 := by omega
        have hEq'' : e + (t + 1) = i := by omega
        have ht : t < q.length := by omega
        have hshift' := hshift (t + 1)
        rw [hEq''] at hshift'
        have hshift₀ := hshift t
        rw [hEq'] at hshift₀
        rw [show v i = q.getVert (t + 1) from hshift'] at hm
        change T.degree (P.getVert (i - 1)) = 2 ∧
          m (P.getVert (i - 1)) ≤ 1 ∧ m (P.getVert (i - 1)) + m (P.getVert i) ≤ k
        rw [hshift₀, hshift']
        exact hlocal t ht hm
    refine subtreeScore_ge_one_of_path hk hT.2.1 U hUc.le hdeg P hP (by omega)
      (hbranch j).2 hmleaf hfirst
      (fun i hi hin hm => ⟨(hp i hi hin.le hm).1, (hp i hi hin.le hm).2.2⟩) ?_ ?_ ?_
    · intro i hi hin hm
      by_contra! h
      exact (not_le_of_gt hm) (by simpa using (hp (i + 1) (by omega) (by omega) h).2.1)
    · intro i hi hin hm
      have hie : e ≤ i := by
        by_contra! h
        have heq : i = 1 := by omega
        rw [heq] at hm
        exact (not_le_of_gt hm) hfirst
      have hiB : v i ∈ B := hsub i hie hin.le (mem_cutSubtree.mpr Reachable.rfl)
      obtain ⟨t, ht, hadj⟩ := hexternal hm
      rcases branchHead_eq_or j with hj | hj
      · rcases branchHead_eq_or t with ht' | ht'
        · exact hxside ht ht' hj _ hiB hadj
        · exact boundary_incidence_x_branch hk' hT hdeg hmax hw hyw hxy htight ht' hj
            (hbranch t).2 (hbranch t).1 hiB hadj
      · exact (boundary_incidence_y_branch hk' hT hdeg hmax hw hyw hxy htight ht hj
          (hbranch t).2 (hbranch t).1 hiB hadj).2
    · intro i hi hin c hc hcp hcs
      have hnext := P.adj_getVert_succ hin
      have hne : v (i + 1) ≠ v (i - 1) := by
        intro h
        have := hP.getVert_injOn (x₁ := i + 1) (x₂ := i - 1)
          (by change i + 1 ≤ P.length; omega) (by change i - 1 ≤ P.length; omega) h
        omega
      have hthree : 3 ≤ T.degree (v i) := by
        have hsub : {c, v (i + 1), v (i - 1)} ⊆ T.neighborFinset (v i) := by
          rw [Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨(T.mem_neighborFinset _ _).mpr hc, (T.mem_neighborFinset _ _).mpr hnext,
            (T.mem_neighborFinset _ _).mpr (hprev i hi hin.le).symm⟩
        have hcard := Finset.card_le_card hsub
        rwa [Finset.card_insert_of_notMem (by
          exact fun hv => (Finset.mem_insert.mp hv).elim hcs
            (fun hv => hcp (Finset.mem_singleton.mp hv))),
          Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton,
          card_neighborFinset_eq_degree] at hcard
      have hie : e ≤ i := by
        by_contra! hh
        have hei : e = 2 := by omega
        have hi' : i = 1 := by omega
        rw [hi', (hdegree hei).1] at hthree
        omega
      have hQ := (cutSubtree_child_subset hT.2.1 hc hcp).trans (hsub i hie hin.le)
      have hoff (t : BranchIndex T x y) : u t ∉ cutSubtree T (v i) c := by
        intro ht
        by_cases htj : t = j
        · subst t
          have h := cutSubtree_child_subset hT.2.1 hnext hcs.symm
            (path_leaf_mem_cutSubtree hP hin)
          have hreach := mem_cutSubtree.mp h
          rw [Sym2.eq_swap (a := c) (b := v i)] at hreach
          exact not_reachable_across_tree_cut hT.2.1 hc hreach (mem_cutSubtree.mp ht) Reachable.rfl
        · exact hout htj (hQ ht)
      exact branch_off_path_incidence_bounds hk hT hdeg hmax hmin hw hyw hxy htight u hbranch
        hindep hc hthree hQ hoff (fun hij hi hj z hz => hxside hij hi hj z (hQ hz))
  by_cases he : exceptional
  · have hj : h = x := he.1
    have hyh : T.Adj y h := hj.symm ▸ hxy.symm
    let P := R.cons hyh
    have hp : P.IsPath := by
      apply (Walk.cons_isPath_iff _ _).mpr
      refine ⟨hR, ?_⟩
      simp only [R, Walk.support_cons, List.mem_cons]
      rintro (heq | heq)
      · exact hyh.ne heq
      · obtain ⟨i, hi, _⟩ := Walk.mem_support_iff_exists_getVert.mp heq
        exact (mem_branchVertices.mp (hi ▸ hqB i)).choose.2 rfl
    have hmX : m h = 0 := by
      have hEq (a : (↑X : Type _)) : m a =
          #((Finset.univ.image (fun i => (u i).val)).filter fun b => G.Adj a.val b) := by
        change leafIncidence G U a = _
        rw [leafIncidence_image]
        have hImage : U.image Subtype.val = Finset.univ.image (fun i => (u i).val) := by
          simp only [U, Finset.image_image, Function.comp_def]
        rw [hImage]
      have hh := (branch_leaves_head_incidence hT hdeg hmax hmin hw hyw hxy htight u hu hbranch).2.2
      rw [hj, hEq]
      exact (hh j he.1 he.2.1 (by simpa only [← hEq] using he.2.2)).1
    have hdegH : T.degree h = 2 := hj ▸ he.2.1
    have hs := applyPath P hp 2 (Or.inr rfl) (by simp [P, R]; omega)
      (fun i => by simp [P, R, Walk.getVert_cons]) (by simp [P])
      (by change m h ≤ 1; omega) (fun _ => ⟨hdegH, hmX⟩)
    have hs' : 1 ≤ subtreeScore G T U y h := by simpa [P] using hs
    have hsingle : (T.neighborFinset h).erase y = {r} := by
      have hr : r ∈ (T.neighborFinset h).erase y := by
        exact Finset.mem_erase.mpr ⟨(branchRoot j).property.2,
          (T.mem_neighborFinset _ _).mpr (branchHead_adj_root j)⟩
      have hc : #((T.neighborFinset h).erase y) = 1 := by
        rw [Finset.card_erase_of_mem ((T.mem_neighborFinset _ _).mpr hyh.symm),
          card_neighborFinset_eq_degree, hdegH]
      exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hr, fun z hz =>
        Finset.card_le_one.mp hc.le z hz r hr⟩
    unfold subtreeScore at hs'
    rw [cutSubtree_sum hT.2.1, hsingle, Finset.sum_singleton] at hs'
    change 1 ≤ 1 - (m h : ℤ) + subtreeScore G T U h r at hs'
    rw [hmX] at hs'
    rw [ite_eq_left he]
    change 0 ≤ subtreeScore G T U h r
    omega
  · have hs := applyPath R hR 1 (Or.inl rfl) (by simp [R]; omega)
      (fun i => by simp [R, Walk.getVert_cons]) rfl
      (by simpa [R] using hRootLight he) (fun h => by omega)
    simpa [R, he] using hs

private theorem selected_leaf_incidence_le [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) {X : Finset V}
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
    (hindep : G.IsIndepSet (((leaves T).image Subtype.val : Finset V) : Set V))
    (hxside : ∀ {i j : BranchIndex T x y}, i ≠ j → branchHead i = x → branchHead j = x →
      ∀ v ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j), G.Adj (u i).val v.val →
        ∃ c, T.Adj v c ∧ T.degree v + T.degree c = k + 2) :
    ∑ z ∈ X, #((Finset.univ.image (fun i => (u i).val)).filter fun a => G.Adj z a) ≤ #X - 1 := by
  let U := Finset.univ.image u
  let m := leafIncidence G U
  let B (j : BranchIndex T x y) := branchVertices (branchComponentEquiv hT.2.1 hxy j)
  let E (j : BranchIndex T x y) := branchHead j = x ∧ T.degree x = 2 ∧ 2 ≤ m (branchRoot j).val
  let f (v : (↑X : Type _)) : ℤ := 1 - (m v : ℤ)
  have hCard := card_branchIndex_of_tight hxy htight
  have hpart : Finset.univ.biUnion B = (Finset.univ.erase x).erase y := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    refine ⟨fun ⟨j, hv⟩ => ?_, fun ⟨hvy, hvx⟩ => ?_⟩
    · obtain ⟨hv, _⟩ := mem_branchVertices.mp hv
      exact ⟨hv.2, hv.1⟩
    · exact (existsUnique_branch_of_ne hT.2.1 hxy hvx hvy).exists
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (BranchIndex T x y)) :
      Set (BranchIndex T x y)) B := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨hv, _⟩ := mem_branchVertices.mp hi
    obtain ⟨a, _, ha⟩ := existsUnique_branch_of_ne hT.2.1 hxy hv.1 hv.2
    exact hij ((ha i hi).trans (ha j hj).symm)
  have hm (v : (↑X : Type _)) : m v =
      #((Finset.univ.image (fun i => (u i).val)).filter fun a => G.Adj v.val a) := by
    change leafIncidence G U v = _
    rw [leafIncidence_image]
    have hImage : U.image Subtype.val = Finset.univ.image (fun i => (u i).val) := by
      simp only [U, Finset.image_image, Function.comp_def]
    rw [hImage]
  have hheads := (branch_leaves_head_incidence hT hdeg hmax hmin hw hyw hxy htight u hu hbranch).2
  have hb (j : BranchIndex T x y) : (if E j then (0 : ℤ) else 1) ≤ ∑ v ∈ B j, f v := by
    have hs := selected_branch_score hk hT hdeg hmax hmin hw hyw hxy htight
      u hu hbranch hindep j (fun hi hix hjx v hv hadj => hxside hi hix hjx v hv hadj)
    simpa only [subtreeScore, cutSubtree_eq_branch hT.2.1 hxy j] using hs
  have hsplit : (∑ v, f v) = (∑ j, ∑ v ∈ B j, f v) + f y + f x := by
    rw [← Finset.sum_biUnion hdisj, hpart,
      Finset.sum_erase_add (s := Finset.univ.erase x) f
        (Finset.mem_erase.mpr ⟨hxy.ne.symm, Finset.mem_univ _⟩),
      Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ x)]
  have htotal : (1 : ℤ) ≤ ∑ v, f v := by
    rw [hsplit]
    have hlower : (∑ j, if E j then (0 : ℤ) else 1) ≤ ∑ j, ∑ v ∈ B j, f v :=
      Finset.sum_le_sum (fun j _ => hb j)
    by_cases hex : ∃ j, E j
    · obtain ⟨j, hj⟩ := hex
      have hE (i : BranchIndex T x y) : E i ↔ i = j :=
        ⟨fun hi => x_side_branch_unique_of_degree_two hxy hj.2.1 hi.1 hj.1,
          fun he => he.symm ▸ hj⟩
      simp only [hE, ← Finset.sum_erase_add (s := Finset.univ)
        (fun i => if i = j then (0 : ℤ) else 1) (Finset.mem_univ j),
        ite_eq_left, add_zero] at hlower
      have hconst : (∑ i ∈ Finset.univ.erase j, if i = j then (0 : ℤ) else 1) = (k : ℤ) - 1 := by
        rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun i hi =>
          ite_eq_right (Finset.mem_erase.mp hi).1)]
        simp [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, hCard]
        omega
      rw [hconst] at hlower
      have hHead : m x + m y ≤ k := by
        rw [hm, hm]
        exact (hheads.2 j hj.1 hj.2.1 (by simpa only [← hm] using hj.2.2)).2
      dsimp [f] at *
      omega
    · have hconst : (∑ i, if E i then (0 : ℤ) else 1) = (k : ℤ) := by
        simp [show ∀ i, ¬ E i from fun i hi => hex ⟨i, hi⟩, hCard]
      rw [hconst] at hlower
      have hHead : m x + m y ≤ k + 1 := by simpa only [hm] using hheads.1
      dsimp [f] at *
      omega
  have hsum : (∑ v, m v) = ∑ z ∈ X,
      #((Finset.univ.image (fun i => (u i).val)).filter fun a => G.Adj z a) := by
    simp_rw [hm]
    rw [← Finset.sum_attach X]
    rfl
  rw [← hsum]
  simp only [f, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ, Fintype.card_coe, ← Nat.cast_sum] at htotal
  omega

private noncomputable def tightNeighbors [Fintype V] (T : SimpleGraph V) (k : ℕ) (y : V) :
    Finset V :=
  (T.neighborFinset y).filter fun x => T.degree x + T.degree y = k + 2

-- Cutting the source stem makes the leaf chord cross the cut. The only possible
-- new leaf is the source root, and the only changed degree among y's neighbors is x's.
private theorem x_side_leaf_swap [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {X : Finset V} {T : SimpleGraph (↑X : Type _)}
    (hT : IsBoundedTreeOn G k X T) (hdeg : ∀ v, T.degree v ≤ k)
    {x y : (↑X : Type _)} (hxy : T.Adj x y) (htight : T.degree x + T.degree y = k + 2)
    {i j : BranchIndex T x y} (hij : i ≠ j) (hi : branchHead i = x) (hj : branchHead j = x)
    {a z : (↑X : Type _)} (ha : T.degree a = 1) (hz : 2 ≤ T.degree z)
    (hai : a ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i))
    (hzj : z ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j))
    (haz : G.Adj a.val z.val)
    (hslack : ∀ v, T.Adj z v → T.degree z + T.degree v < k + 2) :
    let R := T.deleteEdges {s(x, (branchRoot i).val)} ⊔ edge a z
    IsBoundedTreeOn G k X R ∧ #(leaves R) ≤ #(leaves T) ∧
      #(tightNeighbors R k y) < #(tightNeighbors T k y) := by
  intro R
  let c := (branchRoot i).val
  let d := (branchRoot j).val
  let D := T.deleteEdges {s(x, c)}
  have y_out (b : BranchIndex T x y) :
      y ∉ branchVertices (branchComponentEquiv hT.2.1 hxy b) :=
    fun h => (mem_branchVertices.mp h).choose.2 rfl
  have distinct_branch {v : (↑X : Type _)}
      (hv : v ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j)) :
      v ∉ branchVertices (branchComponentEquiv hT.2.1 hxy i) := by
    obtain ⟨hv', _⟩ := mem_branchVertices.mp hv
    obtain ⟨b, _, hb⟩ := existsUnique_branch_of_ne hT.2.1 hxy hv'.1 hv'.2
    exact fun hv' => hij ((hb i hv').trans (hb j hv).symm)
  have hc_mem : c ∈ branchVertices (branchComponentEquiv hT.2.1 hxy i) :=
    mem_branchVertices.mpr ⟨(branchRoot i).property, rfl⟩
  have hd_mem : d ∈ branchVertices (branchComponentEquiv hT.2.1 hxy j) :=
    mem_branchVertices.mpr ⟨(branchRoot j).property, rfl⟩
  have hcd : c ≠ d := fun h => distinct_branch hd_mem (h ▸ hc_mem)
  have hxc : T.Adj x c := hi ▸ branchHead_adj_root i
  have hxd : T.Adj x d := hj ▸ branchHead_adj_root j
  have hcy : c ≠ y := (branchRoot i).property.2
  have hdy : d ≠ y := (branchRoot j).property.2
  have hx : 3 ≤ T.degree x := by
    have hsub : {c, d, y} ⊆ T.neighborFinset x := by
      simp [Finset.insert_subset_iff, hxc, hxd, hxy]
    simpa [hcd, hcy, hdy] using Finset.card_le_card hsub
  obtain ⟨ha', _⟩ := mem_branchVertices.mp hai
  obtain ⟨hz', _⟩ := mem_branchVertices.mp hzj
  have hzc : z ≠ c := fun h => distinct_branch hzj (h.symm ▸ hc_mem)
  have haz' : a ≠ z := fun h => haz.ne (congrArg Subtype.val h)
  have hsep : ¬ D.Reachable a z := by
    have h := not_reachable_across_branch_stem hT.2.1 hxy i hai (distinct_branch hzj)
    rwa [hi] at h
  have hd (v : (↑X : Type _)) :
      R.degree v + (if v = x ∨ v = c then 1 else 0) =
        T.degree v + (if v = a ∨ v = z then 1 else 0) := by
    change (D ⊔ edge a z).degree v + _ = _
    rw [degree_sup_edge D haz' (fun h => hsep h.reachable), Nat.add_right_comm]
    have hcut := degree_delete_edge T hxc v
    change D.degree v + _ = _ at hcut
    by_cases h : v = x ∨ v = c <;> simp only [h, ite_true, ite_false, Nat.add_zero] at hcut ⊢ <;>
      rw [hcut] <;> split_ifs <;> rfl
  have hdx : R.degree x + 1 = T.degree x := by
    simpa [ha'.1.symm, hz'.1.symm] using hd x
  have hdz : R.degree z = T.degree z + 1 := by
    simpa [hz'.1, hzc] using hd z
  have hda : R.degree a + (if a = c then 1 else 0) = 2 := by
    simpa [ha'.1, ha] using hd a
  have hstable {v : (↑X : Type _)} (hva : v ≠ a) (hvz : v ≠ z) :
      R.degree v ≤ T.degree v := by
    have h := hd v
    simp [hva, hvz] at h
    omega
  have ha_cap : R.degree a ≤ 2 := by omega
  have hz_cap : R.degree z ≤ k := by
    have := degree_lt_of_slack_at_tight_edge hT.2.1 hdeg hxy htight hslack
    omega
  have hcap (v : (↑X : Type _)) : R.degree v ≤ k := by
    by_cases hva : v = a
    · exact hva ▸ ha_cap.trans hk
    by_cases hvz : v = z
    · exact hvz ▸ hz_cap
    exact (hstable hva hvz).trans (hdeg v)
  have htarget {v : (↑X : Type _)} (hva : v ≠ a) (hzv : T.Adj z v) :
      R.degree z + R.degree v ≤ k + 2 := by
    have := hstable hva hzv.ne.symm
    have := hslack v hzv
    omega
  have hbound : AdjacentDegreeBound k R := by
    intro u v huv
    rcases huv with hold | hadd
    · have huv := (deleteEdges_adj.mp hold).1
      by_cases hua : u = a
      · subst u
        have := hcap v
        omega
      by_cases hva : v = a
      · subst v
        have := hcap u
        omega
      by_cases huz : u = z
      · subst u
        exact htarget hva huv
      by_cases hvz : v = z
      · subst v
        simpa [Nat.add_comm] using htarget hua huv.symm
      exact (Nat.add_le_add (hstable hua huz) (hstable hva hvz)).trans (hT.2.2 huv)
    · rcases ((edge_adj ..).mp hadd).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  refine ⟨⟨sup_le ((deleteEdges_le _).trans hT.1) ((edge_le_iff
    (G := G.induce (X : Set V))).mpr (Or.inr haz)), isTree_swap_across_cut hT.2.1 hsep,
    hbound⟩, ?_, ?_⟩
  · have oldLeaf {v : (↑X : Type _)} (hv : v ∈ leaves R) (hvc : v ≠ c) :
        v ∈ (leaves T).erase a := by
      have hvR := (Finset.mem_filter.mp hv).2
      have hvx : v ≠ x := fun h => by
        rw [h] at hvR
        omega
      have hvz : v ≠ z := fun h => by
        rw [h] at hvR
        omega
      have hva : v ≠ a := fun h => by
        have hne : a ≠ c := h ▸ hvc
        rw [h] at hvR
        simp [hne, hvR] at hda
      have hvT : T.degree v = 1 := by simpa [hvx, hvc, hva, hvz, hvR] using (hd v).symm
      simp [hva, hvT]
    have haT : a ∈ leaves T := by simp [ha]
    by_cases hac : a = c
    · apply Finset.card_le_card
      intro v hv
      by_cases hvc : v = c
      · exact (hvc.trans hac.symm) ▸ haT
      · exact (Finset.mem_erase.mp (oldLeaf hv hvc)).2
    · have hsub : leaves R ⊆ insert c ((leaves T).erase a) := by
        intro v hv
        by_cases hvc : v = c
        · exact Finset.mem_insert.mpr (Or.inl hvc)
        exact Finset.mem_insert.mpr (Or.inr (oldLeaf hv hvc))
      have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      rw [Finset.card_erase_of_mem haT] at hc
      have hpos := Finset.card_pos.mpr ⟨a, haT⟩
      omega
  · have hya : ¬ T.Adj y a := fun h =>
      hxy.ne (((branch_crossing_iff hT.2.1 hxy i hai (y_out i)).mp h).1.trans hi).symm
    have hyz : ¬ T.Adj y z := fun h =>
      hxy.ne (((branch_crossing_iff hT.2.1 hxy j hzj (y_out j)).mp h).1.trans hj).symm
    have hy_adj (v : (↑X : Type _)) : R.Adj y v ↔ T.Adj y v := by
      change (D.Adj y v ∨ (edge a z).Adj y v) ↔ T.Adj y v
      simp [D, edge_adj, deleteEdges_adj, hxy.ne.symm, hcy.symm,
        ha'.2.symm, hz'.2.symm]
    have hdy' : R.degree y = T.degree y := by
      simpa [hxy.ne.symm, hcy.symm, ha'.2.symm, hz'.2.symm] using hd y
    have hdc : ¬ T.Adj y c := fun h =>
      hxy.ne (((branch_crossing_iff hT.2.1 hxy i hc_mem (y_out i)).mp h).1.trans hi).symm
    have hsub : tightNeighbors R k y ⊆ (tightNeighbors T k y).erase x := by
      intro v hv
      have hv' : R.Adj y v ∧ R.degree v + R.degree y = k + 2 := by
        simpa [tightNeighbors] using hv
      have hvT := (hy_adj v).mp hv'.1
      have hvx : v ≠ x := fun h => by
        have he := hv'.2
        rw [h, hdy'] at he
        omega
      have hvc : v ≠ c := fun h => hdc (h ▸ hvT)
      have hva : v ≠ a := fun h => hya (h ▸ hvT)
      have hvz : v ≠ z := fun h => hyz (h ▸ hvT)
      have hsame : R.degree v = T.degree v := by simpa [hvx, hvc, hva, hvz] using hd v
      exact Finset.mem_erase.mpr ⟨hvx, by
        simpa [tightNeighbors, hvT] using (hsame ▸ hdy' ▸ hv'.2)⟩
    have hxt : x ∈ tightNeighbors T k y := by simp [tightNeighbors, hxy.symm, htight]
    exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hxt)

-- The carrier and its ambient boundary edge are fixed during this minimization.
private theorem exists_boundary_tree_with_x_side_incidence [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : 2 ≤ k) {X : Finset V} {T : SimpleGraph (↑X : Type _)}
    (hT : IsBoundedTreeOn G k X T)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)),
      IsBoundedTreeOn G k Y R → #Y ≤ #X)
    (hmin : ∀ R, IsBoundedTreeOn G k X R → #(leaves T) ≤ #(leaves R))
    (hdeg : ∀ R, IsBoundedTreeOn G k X R → #(leaves R) = #(leaves T) → ∀ v, R.degree v ≤ k)
    {w : V} (hw : w ∉ X) {y : (↑X : Type _)} (hyw : G.Adj y.val w) :
    ∃ (R : SimpleGraph (↑X : Type _)) (hR : IsBoundedTreeOn G k X R),
      #(leaves R) = #(leaves T) ∧
      G.IsIndepSet (((leaves R).image Subtype.val : Finset V) : Set V) ∧
      ∀ {x : (↑X : Type _)} (hxy : R.Adj x y), R.degree x + R.degree y = k + 2 →
        ∀ {i j : BranchIndex R x y}, i ≠ j → branchHead i = x → branchHead j = x →
          ∀ {a z : (↑X : Type _)}, R.degree a = 1 →
            a ∈ branchVertices (branchComponentEquiv hR.2.1 hxy i) →
            z ∈ branchVertices (branchComponentEquiv hR.2.1 hxy j) →
            G.Adj a.val z.val → ∃ v, R.Adj z v ∧ R.degree z + R.degree v = k + 2 := by
  let P (n : ℕ) := ∃ R, IsBoundedTreeOn G k X R ∧ #(leaves R) = #(leaves T) ∧
    #(tightNeighbors R k y) = n
  have hp : ∃ n, P n := ⟨_, T, hT, rfl, rfl⟩
  obtain ⟨R, hR, hRl, hRn⟩ := Nat.find_spec hp
  have hcap := hdeg R hR hRl
  obtain ⟨b, hyb, hb⟩ := (old_neighbors_of_maximal_tree hR hcap hmax hw).2.1 y hyw.symm
  have hy : 2 ≤ R.degree y := by
    have := hcap b
    omega
  have hminR (S : SimpleGraph (↑X : Type _)) (hS : IsBoundedTreeOn G k X S) :
      #(leaves R) ≤ #(leaves S) := hRl ▸ hmin S hS
  have hnoChord {a z : (↑X : Type _)} (ha : R.degree a = 1) (hz : R.degree z = 1) :
      ¬ G.Adj a.val z.val :=
    no_leaf_chord_of_extremal_tree hk hR hcap hmax hminR hw hyw hyb hy ha hz
  refine ⟨R, hR, hRl, ?_, ?_⟩
  · intro a ha z hz _
    obtain ⟨a, haR, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z, hzR, rfl⟩ := Finset.mem_image.mp hz
    exact hnoChord (Finset.mem_filter.mp haR).2 (Finset.mem_filter.mp hzR).2
  · intro x hxy htight i j hij hi hj a z ha hai hzj haz
    obtain ⟨hz', _⟩ := mem_branchVertices.mp hzj
    have hz : 2 ≤ R.degree z := by
      have := (hR.2.1.connected z x).degree_pos_left hz'.1
      have hne : R.degree z ≠ 1 := fun h => hnoChord ha h haz
      omega
    by_contra! hn
    have hslack (v : (↑X : Type _)) (hzv : R.Adj z v) : R.degree z + R.degree v < k + 2 :=
      lt_of_le_of_ne (hR.2.2 hzv) (hn v hzv)
    let S := R.deleteEdges {s(x, (branchRoot i).val)} ⊔ edge a z
    obtain ⟨hS, hSl, hSn⟩ :=
      x_side_leaf_swap hk hR hcap hxy htight hij hi hj ha hz hai hzj haz hslack
    have hSl' : #(leaves S) = #(leaves T) := (le_antisymm hSl (hminR S hS)).trans hRl
    have hSn' := Nat.find_min' hp ⟨S, hS, hSl', rfl⟩
    exact (not_lt_of_ge hSn') (hSn.trans_eq hRn)

-- Count the same incidences by their endpoints in X, as required for the branch estimates.
private theorem leaf_degree_sum_eq_incidence_count [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {X : Finset V} {T : SimpleGraph (↑X : Type _)} (hT : IsBoundedTreeOn G k X T)
    (hdeg : ∀ a, T.degree a ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)), IsBoundedTreeOn G k Y R → #Y ≤ #X)
    {U : Finset V} (hu : ∀ u ∈ U, ∃ a : (↑X : Type _), a.val = u ∧ T.degree a = 1) :
    (∑ u ∈ U, G.degree u) = ∑ z ∈ X, #(U.filter fun u => G.Adj z u) := by
  calc
    (∑ u ∈ U, G.degree u) = ∑ u ∈ U, #(X.filter fun z => G.Adj u z) := by
      apply Finset.sum_congr rfl
      intro u huU
      obtain ⟨a, rfl, ha⟩ := hu u huU
      rw [← card_neighborFinset_eq_degree]
      congr 1
      ext z
      simp only [Finset.mem_filter, mem_neighborFinset]
      exact ⟨fun haz => ⟨leaves_confined_of_maximal_tree hT hdeg hmax ha haz, haz⟩, And.right⟩
    _ = ∑ u ∈ U, ∑ z ∈ X, if G.Adj u z then 1 else 0 := by simp [Finset.sum_boole]
    _ = ∑ z ∈ X, ∑ u ∈ U, if G.Adj u z then 1 else 0 := Finset.sum_comm
    _ = _ := by simp [Finset.sum_boole, adj_comm]

private theorem sharp_witness_of_leaf_incidence [Fintype V] {G : SimpleGraph V} {k : ℕ} {X : Finset V}
    {T : SimpleGraph (↑X : Type _)} (hG : G.Connected) (hT : IsBoundedTreeOn G k X T)
    (hX : #X < Fintype.card V) (hdeg : ∀ a, T.degree a ≤ k)
    (hmax : ∀ (Y : Finset V) (R : SimpleGraph (↑Y : Type _)), IsBoundedTreeOn G k Y R → #Y ≤ #X)
    (U : Finset V) (hU : G.IsIndepSet (U : Set V))
    (hUc : #U = k) (hu : ∀ u ∈ U, ∃ a : (↑X : Type _), a.val = u ∧ T.degree a = 1)
    (hIncidence : ∑ z ∈ X, #(U.filter fun u => G.Adj z u) ≤ #X - 1) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ #I = k + 1 ∧
      k * (∑ v ∈ I, G.degree v) ≤ (k + 1) * (Fintype.card V - 2) := by
  obtain ⟨w, _, _, hw, _, _, _, hp⟩ := boundary_of_maximal_tree hG hT hX hdeg hmax
  have hS := (old_neighbors_of_maximal_tree hT hdeg hmax hw).1
  have hsum := (leaf_degree_sum_eq_incidence_count hT hdeg hmax hu).trans_le hIncidence
  have hwU : w ∉ U := fun h => by
    obtain ⟨a, rfl, _⟩ := hu w h
    exact hw a.property
  have hno {a : V} (ha : a ∈ U) : ¬G.Adj w a := by
    obtain ⟨a, rfl, hleaf⟩ := hu a ha
    exact fun h => hw (leaves_confined_of_maximal_tree hT hdeg hmax hleaf h.symm)
  have hsize := Finset.card_le_univ (insert w X)
  rw [Finset.card_insert_of_notMem hw] at hsize
  let S := X.filter fun a => G.Adj w a
  have hdegw : G.degree w ≤ #S + (Fintype.card V - #X - 1) := by
    have he : G.neighborFinset w ⊆ S ∪ (insert w X)ᶜ := by
      intro v hv
      have hv' := (G.mem_neighborFinset w v).mp hv
      by_cases hvX : v ∈ X
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvX, hv'⟩)
      · exact Finset.mem_union_right _ (by simp [hvX, hv'.ne.symm])
    rw [← card_neighborFinset_eq_degree]
    refine (Finset.card_le_card he).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_compl, Finset.card_insert_of_notMem hw]
    omega
  refine ⟨insert w U, ?_, by rw [Finset.card_insert_of_notMem hwU, hUc], ?_⟩
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | ha
    · exact hno (hb.resolve_left hab.symm)
    · rcases hb with rfl | hb
      · exact fun h => hno ha h.symm
      · exact hU ha hb hab
  · rw [Finset.sum_insert hwU, Nat.add_mul]
    have hsum' : G.degree w + ∑ v ∈ U, G.degree v ≤ (Fintype.card V - 2) + #S := by omega
    calc
      _ ≤ k * ((Fintype.card V - 2) + #S) := Nat.mul_le_mul_left k hsum'
      _ = k * (Fintype.card V - 2) + k * #S := Nat.mul_add ..
      _ ≤ k * (Fintype.card V - 2) + (Fintype.card V - 2) :=
        Nat.add_le_add_left (hS.trans (by omega)) _
      _ = _ := by omega

private theorem no_spanning_tree_and_no_sharp_witness [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (hG : G.Connected)
    (hno : ¬ ∃ T ≤ G, T.IsTree ∧ AdjacentDegreeBound k T)
    (hI : ¬ ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ #I = k + 1 ∧
      k * (∑ v ∈ I, G.degree v) ≤ (k + 1) * (Fintype.card V - 2)) :
    False := by
  have := hG.nonempty
  obtain ⟨X, T₀, ht₀, hmax, hmin₀⟩ := exists_extremal_tree G k
  have hX : #X < Fintype.card V := by
    by_contra! h
    have hXu : X = Finset.univ := Finset.eq_univ_of_card X (le_antisymm (Finset.card_le_univ _) h)
    let e : (↑X : Type _) ≃ V := Equiv.ofBijective Subtype.val
      ⟨Subtype.val_injective, fun v => ⟨⟨v, by simp [hXu]⟩, rfl⟩⟩
    let R := T₀.map e.toEmbedding
    refine hno ⟨R, (map_le_iff_le_comap (f := e.toEmbedding)).mpr (fun _ _ hab => ht₀.1 hab),
      (Iso.map e T₀).isTree_iff.mp ht₀.2.1, ?_⟩
    intro a b hab
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    have hd (x : (↑X : Type _)) : R.degree (e x) = T₀.degree x := by
      simpa only [← ncard_neighborSet, R, Equiv.coe_toEmbedding] using
        T₀.degree_map_apply e.toEmbedding x
    rw [hd, hd]
    exact ht₀.2.2 (map_adj_apply.mp hab)
  have hcap (R : SimpleGraph (↑X : Type _)) (hR : IsBoundedTreeOn G k X R)
      (hRl : #(leaves R) = #(leaves T₀)) (a : (↑X : Type _)) : R.degree a ≤ k := by
    by_contra! hd
    obtain ⟨rfl, hc⟩ := eq_starGraph_of_large_degree hk hR.2.1 hR.2.2 hd
    have hcard : #X = k + 2 := by
      have hdc : (starGraph a).degree a = #X - 1 := by
        simpa only [← ncard_neighborSet, Fintype.card_coe] using degree_starGraph_center (r := a)
      omega
    exact hI (extremal_star_witness hk hX a hcard hR.1
      (fun Y S hS hY => hRl ▸ hmin₀ Y S hS hY))
  obtain ⟨w, y, _, hw, hyw, _, _, hcard⟩ :=
    boundary_of_maximal_tree hG ht₀ hX (hcap T₀ ht₀ rfl) hmax
  obtain ⟨T, ht, hTl, hIndep, hxside⟩ :=
    exists_boundary_tree_with_x_side_incidence hk ht₀ hmax
      (fun R hR => hmin₀ X R hR rfl) hcap hw hyw
  have hdeg := hcap T ht hTl
  have hmin (Y : Finset V) (R : SimpleGraph (↑Y : Type _)) (hR : IsBoundedTreeOn G k Y R)
      (hY : #Y = #X) : #(leaves T) ≤ #(leaves R) := hTl ▸ hmin₀ Y R hR hY
  have hleafWitness (U : Finset V) (hUc : #U = k)
      (hleaf : ∀ u ∈ U, ∃ a : (↑X : Type _), a.val = u ∧ T.degree a = 1)
      (hsum : ∑ v ∈ U, G.degree v ≤ #X - 1) : False := by
    have hU : G.IsIndepSet (U : Set V) := by
      apply hIndep.mono
      intro u hu
      obtain ⟨a, rfl, ha⟩ := hleaf u hu
      exact Finset.mem_image.mpr ⟨a, by simp [ha], rfl⟩
    rw [leaf_degree_sum_eq_incidence_count ht hdeg hmax hleaf] at hsum
    exact hI (sharp_witness_of_leaf_incidence hG ht hX hdeg hmax U hU hUc hleaf hsum)
  by_cases hk2 : k = 2
  · subst k
    obtain ⟨a, b, hab, ha, hb, _, hsum⟩ :=
      extremal_path_endpoints ht hdeg hmax hw hyw hcard
    have hab' : a.val ≠ b.val := fun h => hab (Subtype.ext h)
    apply hleafWitness {a.val, b.val}
    · simp [hab']
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact ⟨a, rfl, ha⟩
      · exact ⟨b, rfl, hb⟩
    · simpa [Finset.sum_insert, hab'] using hsum
  have hk3 : 3 ≤ k := by omega
  obtain ⟨x, hyx, hyxt⟩ :=
    (old_neighbors_of_maximal_tree ht hdeg hmax hw).2.1 y hyw.symm
  have hxy := hyx.symm
  have hxyt : T.degree x + T.degree y = k + 2 := by omega
  obtain ⟨u, hu, hb⟩ := exists_branch_leaves ht.2.1 hxy
  let U := Finset.univ.image (fun i => (u i).val)
  have hUc : #U = k := by
    change #(Finset.univ.image (Subtype.val ∘ u)) = k
    rw [Finset.card_image_of_injective _ (Subtype.val_injective.comp hu), Finset.card_univ,
      card_branchIndex_of_tight hxy hxyt]
  have hleaf : ∀ a ∈ U, ∃ b : (↑X : Type _), b.val = a ∧ T.degree b = 1 := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨u i, rfl, (hb i).2⟩
  have hsum := selected_leaf_incidence_le hk3 ht hdeg hmax (fun R hR => hmin X R hR rfl)
    hw hyw hxy hxyt u hu hb hIndep
    (fun hij hi hj z hz hadj => hxside hxy hxyt hij hi hj (hb _).2 (hb _).1 hz hadj)
  apply hleafWitness U hUc hleaf
  rw [leaf_degree_sum_eq_incidence_count ht hdeg hmax hleaf]
  exact hsum

/-- If no spanning tree satisfies the adjacent-degree bound, an independent set of
`k + 1` vertices has ambient degree sum at most `(n - 2) + (n - 2) / k`, where
`n` is the order of the graph and division is rounded down. -/
theorem exists_independent_degree_sum_le_of_no_bounded_spanning_tree [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) (hG : G.Connected)
    (hno : ¬ ∃ T ≤ G, T.IsTree ∧ AdjacentDegreeBound k T) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ #I = k + 1 ∧
      (∑ v ∈ I, G.degree v) ≤ (Fintype.card V - 2) + (Fintype.card V - 2) / k := by
  classical
  have hex : ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ #I = k + 1 ∧
      k * (∑ v ∈ I, G.degree v) ≤ (k + 1) * (Fintype.card V - 2) := by
    by_contra hI
    exact no_spanning_tree_and_no_sharp_witness hk hG hno hI
  obtain ⟨I, hIndep, hcard, hsum⟩ := hex
  refine ⟨I, hIndep, hcard, ?_⟩
  have hmul : ((∑ v ∈ I, G.degree v) - (Fintype.card V - 2)) * k ≤ Fintype.card V - 2 := by
    rw [Nat.sub_mul, mul_comm _ k, mul_comm (Fintype.card V - 2) k]
    rw [Nat.add_mul, one_mul] at hsum
    omega
  have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < k)).2 hmul
  omega

end D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension
