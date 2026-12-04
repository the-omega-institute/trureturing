/- GID: D5/S3/Combinatorics/Poset/EhrhartZeta/RootedTransportation
   generality: G
   mirror-B: none(waiver:explained-by-matrix-duality-blueprint)
   mirror-E: none(waiver:symbolic-finite-preorder-transportation-proof)
   anchors: []
   utility: none
   digest: Degree vectors of admissible bipartite trees and strict Hall demands. -/

import D5.S3.Combinatorics.Poset.EhrhartZeta.TransportationTree
import D5.S3.Combinatorics.Poset.EhrhartZeta.MatrixEhrhartZeta

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical
open SimpleGraph
open MatrixEhrhartZeta

namespace MatrixTransportation

variable {V : Type*} {G : SimpleGraph V}

/-- The parent of a nonroot vertex is the next vertex on its path to the root. -/
private theorem next_iff_cut (hG : G.IsAcyclic) {a b root : V}
    (p : G.Walk a root) (hp : p.IsPath) (hab : G.Adj a b) :
    ¬(G.deleteEdges {s(a, b)}).Reachable a root ↔ p.snd = b := by
  constructor
  · intro hn
    have he := p.mem_edges_of_not_reachable_deleteEdges hn
    exact (hG.eq_snd_of_adj_start hp hab (p.snd_mem_support_of_mem_edges he)).symm
  · intro hs hreach
    obtain ⟨q, hq⟩ := hreach.exists_isPath
    have hle : G.deleteEdges {s(a, b)} ≤ G := deleteEdges_le _
    have heq : q.map (.ofLE hle) = p := congrArg Subtype.val
      ((hG.subsingleton_path a root).elim ⟨_, hq.mapLe hle⟩ ⟨_, hp⟩)
    have hn : ¬p.Nil := by
      intro hz
      exact hab.ne ((by cases hz; rfl : p.snd = a).symm.trans hs)
    have he : s(a, b) ∈ p.edges := hs ▸ p.mk_start_snd_mem_edges hn
    rw [← heq] at he
    have hqedge : s(a,b) ∈ q.edges := by
      simpa [Walk.edges_map] using he
    have hd := q.edges_subset_edgeSet hqedge
    simp [edgeSet_deleteEdges] at hd

variable {L R : Type*} [Fintype L] [Fintype R] {r : L → R → Prop}
variable {P : Edge r → Prop}

private def parentEdge (root a : L ⊕ R) (e : Edge r) : Prop :=
  P e ∧ (a = e.left ∨ a = e.right) ∧
    ¬((graph P).deleteEdges {e.key}).Reachable a root

omit [Fintype L] [Fintype R] in
private theorem existsUnique_parentEdge (hT : (graph P).IsTree)
    {root a : L ⊕ R} (hne : a ≠ root) :
    ∃! e, parentEdge (P := P) root a e := by
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath a root
  have hnil := Walk.not_nil_of_ne hne (p := p)
  have hadj := p.adj_snd hnil
  have hmem : s(a, p.snd) ∈ (graph P).edgeSet := (SimpleGraph.mem_edgeSet _).mpr hadj
  obtain ⟨e, hek, he⟩ := exists_edge_of_mem_edgeSet hmem
  have witness (d : Edge r) (hd : P d) :
      parentEdge (P := P) root a d ↔ d.key = s(a, p.snd) := by
    constructor
    · rintro ⟨_, h | h, hn⟩
      · subst a
        have hs := (next_iff_cut hT.isAcyclic p hp ((graph_adj_edge P d).mpr hd)).mp hn
        rw [hs]
        rfl
      · subst a
        have hn' : ¬((graph P).deleteEdges {s(d.right,d.left)}).Reachable d.right root := by
          rwa [Sym2.eq_swap]
        have hs := (next_iff_cut hT.isAcyclic p hp ((graph_adj_edge P d).mpr hd).symm).mp hn'
        rw [hs, Sym2.eq_swap]
        rfl
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · refine ⟨hd, Or.inl hl.symm, ?_⟩
        rw [h]
        exact (next_iff_cut hT.isAcyclic p hp hadj).mpr rfl
      · refine ⟨hd, Or.inr hr.symm, ?_⟩
        rw [h]
        exact (next_iff_cut hT.isAcyclic p hp hadj).mpr rfl
  exact ⟨e, (witness e he).mpr hek, fun d hd =>
    Edge.key_injective (((witness d hd.1).mp hd).trans hek.symm)⟩


private theorem reaches_one_endpoint {a b v : V} (p : G.Walk v a) :
    (G.deleteEdges {s(a, b)}).Reachable v a ∨
      (G.deleteEdges {s(a, b)}).Reachable v b := by
  have follow {x y : V} (q : G.Walk x y)
      (hy : (G.deleteEdges {s(a, b)}).Reachable y a ∨
        (G.deleteEdges {s(a, b)}).Reachable y b) :
      (G.deleteEdges {s(a, b)}).Reachable x a ∨
        (G.deleteEdges {s(a, b)}).Reachable x b := by
    induction q with
    | nil => exact hy
    | @cons u w _ h p ih =>
      by_cases he : s(u, w) = s(a, b)
      · rcases Sym2.eq_iff.mp he with h' | h'
        · exact Or.inl (h'.1 ▸ Reachable.rfl)
        · exact Or.inr (h'.1 ▸ Reachable.rfl)
      · have hd := (deleteEdges_adj.mpr ⟨h, fun hm => he (Set.mem_singleton_iff.mp hm)⟩ :
            (G.deleteEdges {s(a,b)}).Adj u w).reachable
        exact (ih hy).imp (hd.trans ·) (hd.trans ·)
  exact follow p (Or.inl Reachable.rfl)

omit [Fintype L] [Fintype R] in
private theorem right_parent_iff (hT : (graph P).IsTree) (root : L ⊕ R)
    {e : Edge r} (he : P e) :
    parentEdge (P := P) root e.right e ↔
      ((graph P).deleteEdges {e.key}).Reachable e.left root := by
  have hcut : ¬((graph P).deleteEdges {e.key}).Reachable e.left e.right :=
    isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic)
      ((graph_adj_edge P e).mpr he))
  constructor
  · intro h
    obtain ⟨p⟩ := hT.connected.preconnected root e.left
    exact ((reaches_one_endpoint (b := e.right) p).resolve_right
      (fun hr => h.2.2 hr.symm)).symm
  · intro hl
    exact ⟨he, Or.inr rfl, fun hr => hcut (hl.trans hr.symm)⟩

private noncomputable def childEdges (root : L ⊕ R) : Finset (Edge r) :=
  Finset.univ.filter fun e => parentEdge (P := P) root e.left e

private noncomputable def rightChildren (root : L ⊕ R) (v : R) : Finset (Edge r) :=
  (childEdges (P := P) root).filter fun e => v = e.val.2

/-- At a right vertex the children are precisely its incident edges minus its parent edge. -/
noncomputable def rightDegreeMinusOne (P : Edge r → Prop) (v : R) : ℕ :=
  ((Finset.univ.filter fun e : Edge r => P e ∧ v = e.val.2).card - 1)

private theorem rightChildren_card (hT : (graph P).IsTree) (root : L) (v : R) :
    (rightChildren (P := P) (.inl root) v).card = rightDegreeMinusOne P v := by
  classical
  obtain ⟨d, hd, huniq⟩ := existsUnique_parentEdge hT
    (a := .inr v) (root := .inl root) (by simp)
  have hvr : (.inr v : L ⊕ R) = d.right := hd.2.1.resolve_left (by simp [Edge.left])
  have hv : v = d.val.2 := Sum.inr.inj hvr
  have hset : (Finset.univ.filter fun e : Edge r => P e ∧ v = e.val.2) =
      insert d (rightChildren (P := P) (.inl root) v) := by
    ext e
    simp only [rightChildren, childEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    change P e ∧ v = e.val.2 ↔
      e = d ∨ parentEdge (P := P) (.inl root) e.left e ∧ v = e.val.2
    constructor
    · rintro ⟨he, hv'⟩
      by_cases h : ((graph P).deleteEdges {e.key}).Reachable e.left (.inl root)
      · exact Or.inl (huniq e (show parentEdge _ (.inr v) e from
          (congrArg Sum.inr hv').symm ▸ (right_parent_iff hT (.inl root) he).mpr h))
      · exact Or.inr ⟨⟨he, Or.inl rfl, h⟩, hv'⟩
    · rintro (rfl | ⟨he, hv⟩)
      · exact ⟨hd.1, hv⟩
      · exact ⟨he.1, hv⟩
  have hnot : d ∉ rightChildren (P := P) (.inl root) v := by
    intro hmem
    have hl := ((Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2).2.2
    exact hl ((right_parent_iff hT (.inl root) hd.1).mp (hvr ▸ hd))
  rw [rightDegreeMinusOne, hset, Finset.card_insert_of_notMem hnot, Nat.add_sub_cancel]

private noncomputable def parentFlow (P : Edge r → Prop) (root : L) : Flow r :=
  fun e => if parentEdge (P := P) (.inl root) e.left e then 1 else 0

private theorem parentFlow_row (hT : (graph P).IsTree) (root u : L) :
    row (parentFlow P root) u = if u = root then 0 else 1 := by
  rw [row_eq_sum]
  by_cases h : u = root
  · subst u
    simp only [ite_true]
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : root = e.val.1
    · have hk : ¬parentEdge (P := P) (.inl root) e.left e := by
        intro hp
        exact hp.2.2 (by simp [Edge.left, he])
      rw [ite_eq_left he, parentFlow, ite_eq_right hk]
    · simp [he]
  · obtain ⟨d, hd, huniq⟩ := existsUnique_parentEdge hT
      (a := .inl u) (root := .inl root) (by simpa)
    have hld : (.inl u : L ⊕ R) = d.left := hd.2.1.resolve_right (by simp [Edge.right])
    have hdu : u = d.val.1 := Sum.inl.inj hld
    rw [Finset.sum_eq_single d _ (by simp)]
    · rw [ite_eq_left hdu, ite_eq_right h, parentFlow, ite_eq_left (hld ▸ hd)]
    · intro e _ hne
      by_cases he : u = e.val.1
      · have hl : (.inl u : L ⊕ R) = e.left := congrArg Sum.inl he
        have hk : ¬parentEdge (P := P) (.inl root) e.left e :=
          fun hp => hne (huniq e (hl.symm ▸ hp))
        simp [he, parentFlow, hk]
      · simp [he]

private theorem parentFlow_col (hT : (graph P).IsTree) (root : L) (v : R) :
    col (parentFlow P root) v = (rightDegreeMinusOne P v : ℤ) := by
  rw [← rightChildren_card hT root v, col_eq_sum, rightChildren, childEdges, Finset.filter_filter]
  simp only [parentFlow, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
    Nat.cast_one]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : v = e.val.2 <;> simp [h]

private noncomputable def rootPath (hT : (graph P).IsTree) (root : L) (v : R) :
    (graph P).Path (.inl root) (.inr v) :=
  ⟨(hT.connected.exists_isPath _ _).choose, (hT.connected.exists_isPath _ _).choose_spec⟩

private noncomputable def pathCorrection (hT : (graph P).IsTree) (root : L) : Flow r :=
  ∑ v : R, walkFlow (rootPath hT root v).val

private theorem pathCorrection_balance (hT : (graph P).IsTree) (root : L) (w : L ⊕ R) :
    balance (pathCorrection hT root) w =
      (Fintype.card R : ℤ) * indicator w (.inl root) -
        ∑ v : R, indicator w (.inr v) := by
  unfold pathCorrection
  rw [balance_sum]
  simp_rw [balance_walkFlow (graph_mono fun _ _ => trivial), Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [Fintype L] in
private theorem pathCorrection_off_tree (hT : (graph P).IsTree) (root : L)
    (e : Edge r) (he : ¬P e) : pathCorrection hT root e = 0 := by
  simp only [pathCorrection, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro v _
  apply walkFlow_eq_zero_of_notMem
  intro hm
  exact he ((graph_adj_edge P e).mp ((SimpleGraph.mem_edgeSet _).mp
    ((rootPath hT root v).val.edges_subset_edgeSet hm)))

private theorem pathCorrection_row (hT : (graph P).IsTree) (root u : L) :
    row (pathCorrection hT root) u = if u = root then (Fintype.card R : ℤ) else 0 := by
  rw [row, pathCorrection_balance]
  by_cases h : u = root <;> simp [indicator, h]

private theorem pathCorrection_col (hT : (graph P).IsTree) (root : L) (v : R) :
    col (pathCorrection hT root) v = 1 := by
  rw [col, pathCorrection_balance]
  simp [indicator]


private noncomputable def rootedFlow (hT : (graph P).IsTree) (root : L) : Flow r :=
  (Fintype.card R : ℤ) • parentFlow P root + pathCorrection hT root

omit [Fintype L] in
private theorem rootedFlow_off_tree (hT : (graph P).IsTree) (root : L)
    (e : Edge r) (he : ¬P e) : rootedFlow hT root e = 0 := by
  simp [rootedFlow, parentFlow, pathCorrection_off_tree hT root e he, parentEdge, he]

/-- The signed path correction has a cut formula. The root contribution cancels
the parent contribution when the root lies on the other side of the cut. -/
private theorem rootedFlow_on_tree (hT : (graph P).IsTree) (root : L)
    (e : Edge r) (he : P e) :
    rootedFlow hT root e = (Fintype.card R : ℤ) - ((rightCut (graph P) e).card : ℤ) := by
  have hroot : root ∈ leftCut (graph P) e ↔
      ((graph P).deleteEdges {e.key}).Reachable e.left (.inl root) := by
    simp [leftCut]
  have hparent : parentEdge (P := P) (.inl root) e.left e ↔
      root ∉ leftCut (graph P) e := by simp [parentEdge, he, hroot]
  rw [rootedFlow, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul,
    forest_edge_eq_cut hT.isAcyclic (pathCorrection_off_tree hT root) he]
  simp_rw [pathCorrection_row, pathCorrection_col]
  rw [Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases hr : root ∈ leftCut (graph P) e <;>
    simp [parentFlow, hparent, hr, sub_eq_add_neg]

private theorem rootedFlow_bounds (hT : (graph P).IsTree) (root : L)
    (e : Edge r) (he : P e) :
    0 < rootedFlow hT root e ∧ rootedFlow hT root e ≤ Fintype.card R := by
  have hn : e.val.2 ∉ rightCut (graph P) e := by
    simp only [rightCut, Finset.mem_filter, Finset.mem_univ, true_and]
    exact
      (isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic)
        ((graph_adj_edge P e).mpr he)))
  have hcard : (rightCut (graph P) e).card < Fintype.card R := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h => hn (h ▸ Finset.mem_univ _)⟩)
  rw [rootedFlow_on_tree hT root e he]
  exact ⟨sub_pos.mpr (by exact_mod_cast hcard), sub_le_self _ (Int.natCast_nonneg _)⟩

private theorem rootedFlow_feasible (hT : (graph P).IsTree) (root : L) :
    Feasible (fun _ => (Fintype.card R : ℤ))
      (fun v => (Fintype.card R : ℤ) * (rightDegreeMinusOne P v : ℤ) + 1)
      (rootedFlow hT root) := by
  refine ⟨fun e => ?_, fun u => ?_, fun v => ?_⟩
  · by_cases he : P e
    · exact (rootedFlow_bounds hT root e he).1.le
    · rw [rootedFlow_off_tree hT root e he]
  · rw [show row (rootedFlow hT root) u =
          (Fintype.card R : ℤ) * row (parentFlow P root) u +
            row (pathCorrection hT root) u by
        simp only [row, rootedFlow, balance_add, balance_smul],
      parentFlow_row hT, pathCorrection_row]
    split <;> simp
  · rw [show col (rootedFlow hT root) v =
          (Fintype.card R : ℤ) * col (parentFlow P root) v +
            col (pathCorrection hT root) v by
        simp only [col, rootedFlow, balance_add, balance_smul, neg_add, mul_neg],
      parentFlow_col hT, pathCorrection_col]

private theorem rootedFlow_support (hT : (graph P).IsTree) (root : L) :
    support (rootedFlow hT root) = graph P := by
  have hp (e : Edge r) : (0 < rootedFlow hT root e) ↔ P e := by
    refine ⟨fun h => ?_, fun h => (rootedFlow_bounds hT root e h).1⟩
    by_contra he
    rw [rootedFlow_off_tree hT root e he] at h
    exact lt_irrefl _ h
  exact le_antisymm (graph_mono fun e => (hp e).mp) (graph_mono fun e => (hp e).mpr)


private theorem sum_rows (f : Flow r) : ∑ u, row f u = ∑ e, f e := by
  simp_rw [row_eq_sum]
  rw [Finset.sum_comm]
  simp

private theorem sum_cols (f : Flow r) : ∑ v, col f v = ∑ e, f e := by
  simp_rw [col_eq_sum]
  rw [Finset.sum_comm]
  simp

private theorem uniform_feasible_strict [Nonempty R] {x : R → ℕ} {f : Flow r}
    (hf : Feasible (fun _ => (Fintype.card R : ℤ))
      (fun v => (Fintype.card R : ℤ) * (x v : ℤ) + 1) f) :
    (∑ v, x v) + 1 = Fintype.card L ∧
      ∀ S : Finset R, S.Nonempty → ∑ v ∈ S, x v < (neighbors r S).card := by
  let M : ℤ := Fintype.card R
  have hM : 0 < M := by
    change 0 < (Fintype.card R : ℤ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card R)
  change (∀ e, 0 ≤ f e) ∧ (∀ u, row f u = M) ∧
    (∀ v, col f v = M * (x v : ℤ) + 1) at hf
  have ht : ∑ v, col f v = ∑ u, row f u := (sum_cols f).trans (sum_rows f).symm
  simp_rw [hf.2.1, hf.2.2, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at ht
  have ht' : M * ((∑ v, (x v : ℤ)) + 1) = M * (Fintype.card L : ℤ) := by
    rw [mul_add, mul_one, mul_comm M (Fintype.card L : ℤ)]
    exact ht
  have hsum : (∑ v, x v) + 1 = Fintype.card L := by
    exact_mod_cast mul_left_cancel₀ hM.ne' ht'
  refine ⟨hsum, ?_⟩
  intro S hS
  let U := neighbors r S
  have hUS (e : Edge r) (he : e.val.2 ∈ S) : e.val.1 ∈ U := by
    simp only [U, neighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨e.val.2, he, e.property⟩
  have hcut := cut_balance f U S
  have hnonneg : 0 ≤ (∑ u ∈ U, row f u) - ∑ v ∈ S, col f v := by
    rw [hcut]
    apply Finset.sum_nonneg
    intro e _
    by_cases he : e.val.2 ∈ S
    · simp [he, hUS e he]
    · by_cases hu : e.val.1 ∈ U
      · simpa [he, hu] using hf.1 e
      · simp [he, hu]
  simp_rw [hf.2.1, hf.2.2, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, mul_one] at hnonneg
  have hspos : 0 < (S.card : ℤ) := by exact_mod_cast Finset.card_pos.mpr hS
  by_contra! h
  have h' : (U.card : ℤ) ≤ ∑ v ∈ S, (x v : ℤ) := by exact_mod_cast h
  have hmul := mul_le_mul_of_nonneg_left h' hM.le
  have hsame : (U.card : ℤ) * M = M * (U.card : ℤ) := mul_comm _ _
  omega

/-- The right degree-minus-one vector of a spanning tree satisfies the strict Hall bounds. -/
private noncomputable def treeDemands [Nonempty R] (hT : (graph P).IsTree) (root : L) :
    StrictHallDemands r :=
  ⟨rightDegreeMinusOne P, uniform_feasible_strict (rootedFlow_feasible hT root)⟩

private theorem demand_of_support [Nonempty R] (hT : (graph P).IsTree) (root : L)
    {x : StrictHallDemands r} {f : Flow r}
    (hf : Feasible (fun _ => (Fintype.card R : ℤ))
      (fun v => (Fintype.card R : ℤ) * (x.val v : ℤ) + 1) f)
    (hs : support f = graph P) : treeDemands hT root = x := by
  let M : ℤ := Fintype.card R
  let g := rootedFlow hT root
  have hM : 0 < M := by
    change 0 < (Fintype.card R : ℤ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card R)
  have hg := rootedFlow_feasible hT root
  have hfP (e : Edge r) : 0 < f e ↔ P e := by
    rw [← support_adj_edge, hs, graph_adj_edge]
  have hzero (e : Edge r) (he : ¬P e) : f e = 0 :=
    le_antisymm (not_lt.mp (he ∘ (hfP e).mp)) (hf.1 e)
  have hdvd := forest_flow_sub_dvd hT.isAcyclic hzero (rootedFlow_off_tree hT root)
    (M := M)
    (fun u => by rw [hf.2.1 u, hg.2.1 u, sub_self]; exact dvd_zero _)
    (fun v => by
      rw [hf.2.2 v, hg.2.2 v]
      change M ∣ M * (x.val v : ℤ) + 1 - (M * (rightDegreeMinusOne P v : ℤ) + 1)
      rw [add_sub_add_right_eq_sub, ← mul_sub]
      exact dvd_mul_right _ _)
  have hle (e : Edge r) : g e ≤ f e := by
    by_cases he : P e
    · obtain ⟨z, hz⟩ := hdvd e
      have hb := (rootedFlow_bounds hT root e he).2
      have hpos := (hfP e).mpr he
      change f e - g e = M * z at hz
      change g e ≤ M at hb
      by_contra! hn
      have hzlt : z < 0 := by
        by_contra! hzge
        have := mul_nonneg hM.le hzge
        omega
      have hmul := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) hM.le
      rw [mul_neg_one] at hmul
      omega
    · rw [show g e = 0 from rootedFlow_off_tree hT root e he, hzero e he]
  have htot : ∑ e, g e = ∑ e, f e := by
    rw [← sum_rows, ← sum_rows]
    exact Finset.sum_congr rfl fun u _ => (hg.2.1 u).trans (hf.2.1 u).symm
  have hfg : g = f := by
    funext e
    apply le_antisymm (hle e)
    by_contra! hlt
    exact (Finset.sum_lt_sum (fun d _ => hle d) ⟨e, Finset.mem_univ e, hlt⟩).ne htot
  apply Subtype.ext
  funext v
  have hm : M * (rightDegreeMinusOne P v : ℤ) = M * (x.val v : ℤ) := by
    have h := (hg.2.2 v).symm.trans ((congrArg (fun z => col z v) hfg).trans (hf.2.2 v))
    exact add_right_cancel h
  exact_mod_cast mul_left_cancel₀ hM.ne' hm


/-- Spanning trees selected by the fundamental-cycle test for the given edge order. -/
def AdmissibleTrees (r : L → R → Prop) [LinearOrder (Edge r)] :=
  {P : Edge r → Prop // ∃ hT : (graph P).IsTree, PassesCycleTest hT}

private theorem exists_minimum_tree [Nonempty R] [LinearOrder (Edge r)]
    (root : L) (x : StrictHallDemands r) :
    ∃ f : Flow r,
      IsMinimum (fun _ => (Fintype.card R : ℤ))
        (fun v => (Fintype.card R : ℤ) * (x.val v : ℤ) + 1) f ∧
      (support f).IsTree := by
  obtain ⟨f, hr, hc, hs⟩ := strictHall_exists_perturbedTransport r x
  have hfeas := feasible_of_matrix (r := r)
    (a := fun _ => (Fintype.card R : ℤ))
    (b := fun v => (Fintype.card R : ℤ) * (x.val v : ℤ) + 1)
    (fun u v => (f u v : ℤ))
    (fun _ _ => Int.natCast_nonneg _)
    (by intro u; exact_mod_cast hr u)
    (by intro v; exact_mod_cast hc v)
    (by intro u v hp; exact hs u v (by exact_mod_cast hp))
  obtain ⟨g, hg⟩ := exists_minimum ⟨_, hfeas⟩
  exact ⟨g, hg, minimum_isTree hg root le_rfl
    (fun _ => by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card R))
    (fun _ _ => dvd_rfl)⟩

/-- Every strict Hall vector occurs on exactly one admissible spanning tree. -/
noncomputable def admissibleTreesEquivStrictHall (r : L → R → Prop)
    [Nonempty R] [LinearOrder (Edge r)] (root : L) :
    AdmissibleTrees r ≃ StrictHallDemands r := by
  let d (T : AdmissibleTrees r) :=
    treeDemands T.property.choose root
  have opt (T : AdmissibleTrees r) :
      IsMinimum (fun _ => (Fintype.card R : ℤ))
        (fun v => (Fintype.card R : ℤ) * ((d T).val v : ℤ) + 1)
        (rootedFlow T.property.choose root) :=
    (minimum_iff_cycleTest T.property.choose
      (rootedFlow_feasible T.property.choose root)
      (rootedFlow_support T.property.choose root)).mpr T.property.choose_spec
  refine Equiv.ofBijective d ⟨?_, ?_⟩
  · intro T U h
    have hu := opt U
    rw [← h] at hu
    have heq := (opt T).unique hu
    have hs := (rootedFlow_support T.property.choose root).symm.trans
      ((congrArg support heq).trans (rootedFlow_support U.property.choose root))
    apply Subtype.ext
    funext e
    exact propext ((graph_adj_edge T.val e).symm.trans
      ((show (graph T.val).Adj e.left e.right ↔ (graph U.val).Adj e.left e.right by rw [hs]).trans
        (graph_adj_edge U.val e)))
  · intro x
    obtain ⟨f, hf, ht⟩ := exists_minimum_tree root x
    let T : AdmissibleTrees r :=
      ⟨fun e => 0 < f e, ht, (minimum_iff_cycleTest ht hf.1 rfl).mp hf⟩
    exact ⟨T, demand_of_support T.property.choose root hf.1 rfl⟩

end MatrixTransportation
