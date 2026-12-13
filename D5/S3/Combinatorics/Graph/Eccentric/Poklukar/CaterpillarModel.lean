/- GID: D5/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarModel
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarModel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Isomorphisms and exact parameters for trees with only leaves off the spine. -/

import D5.S3.Combinatorics.Graph.Eccentric.Poklukar.LeafTransfer
import D5.S3.Combinatorics.Graph.Eccentric.Poklukar.CaterpillarScore

set_option autoImplicit false

open SimpleGraph
open Poklukar.Caterpillar (Graph parts root leaf adj_root_root adj_leaf_iff)
open Trureturing.OpenProblems.BinghamCaterpillarPs3Family (Vertex)

namespace Poklukar.Classification

universe u v

section Invariants

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

private theorem edist_le_map (g : G →g H) (x y : V) : H.edist (g x) (g y) ≤ G.edist x y := by
  apply le_iInf
  intro p
  simpa only [Walk.length_map] using (p.map g).edist_le

private theorem edist_iso (f : G ≃g H) (x y : V) : H.edist (f x) (f y) = G.edist x y := by
  exact (edist_le_map f.toHom x y).antisymm (by simpa using edist_le_map f.symm.toHom (f x) (f y))

private theorem eccent_iso (f : G ≃g H) (x : V) : H.eccent (f x) = G.eccent x := by
  unfold SimpleGraph.eccent
  rw [← f.toEquiv.iSup_comp (g := H.edist (f x))]
  exact congrArg iSup (funext (edist_iso f x))

theorem diam_iso (f : G ≃g H) : H.diam = G.diam := by
  unfold SimpleGraph.diam SimpleGraph.ediam
  rw [← f.toEquiv.iSup_comp (g := H.eccent)]
  exact congrArg (fun g : V → ℕ∞ => (iSup g).toNat) (funext (eccent_iso f))

open scoped Classical in
theorem inverseIndex_eq_canonicalScore [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    SimpleGraph.Poklukar.inverseIndex G = Poklukar.Caterpillar.inverseIndex G := by
  exact congrArg (fun inst : DecidableRel G.Adj =>
    @Poklukar.Caterpillar.inverseIndex V _ G inst) (Subsingleton.elim _ _)

open scoped Classical in
theorem inverseIndex_iso [Fintype V] [Fintype W] (f : G ≃g H) :
    SimpleGraph.Poklukar.inverseIndex G = SimpleGraph.Poklukar.inverseIndex H := by
  unfold SimpleGraph.Poklukar.inverseIndex SimpleGraph.Poklukar.inverseContribution
    SimpleGraph.Poklukar.eccentricity
  apply Finset.sum_equiv f.toEquiv (by simp)
  intro x _
  change _ = ((H.eccent (f x)).toNat : ℚ) / (H.degree (f x) : ℚ)
  rw [eccent_iso f x, f.degree_eq x]

end Invariants

section Spine

variable {V : Type u} {T : SimpleGraph V} {D : ℕ}

private theorem cases_vertex (k : Fin (D + 1) → ℕ) {p : Vertex (parts k) → Prop}
    (hr : ∀ i, p (root k i)) (hl : ∀ i j, p (leaf k i j)) (z : Vertex (parts k)) :
    p z := by
  obtain ⟨i, j⟩ := z
  exact Fin.cases (motive := fun j : Fin (k i + 1) => p ⟨i, j⟩) (hr i) (hl i) j

private def iso_of_root_and_leaf (k : Fin (D + 1) → ℕ)
    (f : Vertex (parts k) ≃ V)
    (hr : ∀ i j, T.Adj (f (root k i)) (f (root k j)) ↔ (pathGraph (D + 1)).Adj i j)
    (hl : ∀ i j z, T.Adj (f (leaf k i j)) z ↔ z = f (root k i)) :
    Graph k ≃g T where
  toEquiv := f
  map_rel_iff' {a b} := by
    induction a using cases_vertex k with
    | hr i =>
      induction b using cases_vertex k with
      | hr j => exact (hr i j).trans (adj_root_root k).symm
      | hl j l => rw [← T.adj_comm, hl, ← (Graph k).adj_comm, adj_leaf_iff, f.apply_eq_iff_eq]
    | hl i j => rw [hl, adj_leaf_iff, f.apply_eq_iff_eq]

/-- Reversing the spine and its attachment counts preserves the caterpillar. -/
def reverseCaterpillarIso (k : Fin (D + 1) → ℕ) :
    Graph (fun i => k i.rev) ≃g Graph k := by
  let l := fun i : Fin (D + 1) => k i.rev
  let f : Vertex (parts l) ≃ Vertex (parts k) :=
    Equiv.sigmaCongr Fin.revPerm fun i => finCongr (rfl : l i + 1 = k i.rev + 1)
  have hr (i) : f (root l i) = root k i.rev := rfl
  have hl (i j) : f (leaf l i j) = leaf k i.rev j := rfl
  apply iso_of_root_and_leaf l f
  · intro i j
    rw [hr, hr, adj_root_root, pathGraph_adj, pathGraph_adj]
    simp only [Fin.val_rev]
    have hi := i.isLt
    have hj := j.isLt
    omega
  · intro i j z
    rw [hl, hr, adj_leaf_iff]

variable [Fintype V]

/-- The fiber of off-spine leaves with the specified spine parent. -/
abbrev LeafFiber (T : SimpleGraph V) (P : Fin (D + 1) → V) (i : Fin (D + 1)) :=
  {x : V // x ∉ Set.range P ∧ T.Adj x (P i)}

open scoped Classical in
noncomputable def attachmentCounts (T : SimpleGraph V) (P : Fin (D + 1) → V) :
    Fin (D + 1) → ℕ := fun i => Fintype.card (LeafFiber T P i)

open scoped Classical in
private theorem leaf_adj_unique {x a : V} (hx : T.degree x = 1) (ha : T.Adj x a) (y : V) :
    T.Adj x y ↔ y = a := by
  obtain ⟨_, _, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
  exact ⟨fun hy => (hu _ hy).trans (hu _ ha).symm, fun h => h.symm ▸ ha⟩

open scoped Classical in
private theorem off_spine_has_parent (hT : T.IsTree) (P : Fin (D + 1) → V)
    (hoff : ∀ x ∉ Set.range P, T.degree x = 1) {x : V} (hx : x ∉ Set.range P) :
    ∃ i, T.Adj x (P i) := by
  obtain ⟨q, hq, _⟩ := hT.connected.exists_path_of_dist x (P 0)
  have hne : x ≠ P 0 := fun e => hx ⟨0, e.symm⟩
  have hq0 : 0 < q.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hne)
  have hfirst : T.Adj x (q.getVert 1) := by simpa using q.adj_getVert_succ hq0
  by_contra! hno
  have hy : q.getVert 1 ∉ Set.range P := by
    rintro ⟨i, hi⟩
    exact hno i (hi.symm ▸ hfirst)
  have hq1 : 1 < q.length := by
    by_contra! h
    have he : q.length = 1 := by omega
    exact hy ⟨0, by simpa only [he] using q.getVert_length.symm⟩
  have hsecond := q.adj_getVert_succ hq1
  have he : q.getVert 2 = x := (leaf_adj_unique (hoff _ hy) hfirst.symm _).mp hsecond
  have hz : (2 : ℕ) = 0 := hq.getVert_injOn (by simp; omega) (by simp) (by simpa using he)
  omega

open scoped Classical in
/-- A tree with only leaves outside an induced spine is isomorphic to the
caterpillar whose attachment fibers are the leaves of each spine parent. -/
noncomputable def isoOfSpineLeaves (hT : T.IsTree) (P : Fin (D + 1) → V)
    (hinj : Function.Injective P)
    (hadj : ∀ i j, T.Adj (P i) (P j) ↔ (pathGraph (D + 1)).Adj i j)
    (hoff : ∀ x ∉ Set.range P, T.degree x = 1) : Graph (attachmentCounts T P) ≃g T := by
  let k := attachmentCounts T P
  let e (i : Fin (D + 1)) : Fin (k i) ≃ LeafFiber T P i :=
    (Fintype.equivFin (LeafFiber T P i)).symm
  let g : Vertex (parts k) → V := fun ⟨i, j⟩ => Fin.cases (P i) (fun l => (e i l).val) j
  have gr (i) : g (root k i) = P i := rfl
  have gl (i j) : g (leaf k i j) = (e i j).val := rfl
  have hg : Function.Bijective g := by
    constructor
    · intro s t
      induction s using cases_vertex k with
      | hr i =>
        induction t using cases_vertex k with
        | hr j =>
          intro h
          exact congrArg (root k) (hinj (by simpa only [gr] using h))
        | hl j l =>
          intro h
          exact ((e j l).property.1 ⟨i, by simpa only [gr, gl] using h⟩).elim
      | hl i l =>
        induction t using cases_vertex k with
        | hr j =>
          intro h
          exact ((e i l).property.1 ⟨j, by simpa only [gr, gl] using h.symm⟩).elim
        | hl j s =>
          intro h
          rw [gl, gl] at h
          have hh : T.Adj (e i l).val (P j) := h ▸ (e j s).property.2
          have hij := hinj ((leaf_adj_unique (hoff _ (e i l).property.1)
            (e i l).property.2 _).mp hh)
          subst j
          exact congrArg (leaf k i) ((e i).injective (Subtype.ext h))
    · intro x
      by_cases hx : x ∈ Set.range P
      · obtain ⟨i, rfl⟩ := hx
        exact ⟨root k i, gr i⟩
      · obtain ⟨i, hi⟩ := off_spine_has_parent hT P hoff hx
        let z : LeafFiber T P i := ⟨x, hx, hi⟩
        exact ⟨leaf k i ((e i).symm z), by rw [gl, Equiv.apply_symm_apply]⟩
  apply iso_of_root_and_leaf k (Equiv.ofBijective g hg)
  · exact hadj
  · intro i j z
    exact leaf_adj_unique (hoff _ (e i j).property.1) (e i j).property.2 z

open scoped Classical in
/-- The graph isomorphism for a spine specified by a simple walk. -/
noncomputable def isoOfPathLeaves {a b : V} (hT : T.IsTree) (p : T.Walk a b)
    (hp : p.IsPath) (hoff : ∀ x ∉ p.support, T.degree x = 1) :
    Graph (attachmentCounts T (fun i : Fin (p.length + 1) => p.getVert i)) ≃g T := by
  apply isoOfSpineLeaves hT
  · intro i j he
    exact Fin.ext (hp.getVert_injOn (by simpa using Nat.le_of_lt_succ i.isLt)
      (by simpa using Nat.le_of_lt_succ j.isLt) he)
  · intro i j
    rw [← dist_eq_one_iff_adj, TreeContact.dist_getVert_eq_natDist hT p hp, pathGraph_adj]
    simp only [Nat.dist]
    omega
  · intro x hx
    apply hoff x
    intro h
    obtain ⟨i, hi, hlen⟩ := Walk.mem_support_iff_exists_getVert.mp h
    exact hx ⟨⟨i, Nat.lt_succ_of_le hlen⟩, hi⟩

end Spine

end Poklukar.Classification


set_option autoImplicit false

open SimpleGraph
open Poklukar.Caterpillar
open D5.S3.Combinatorics.Graph.Distances.Transmission
  (treePath treePath_isPath edge_distance_of_notMem)

namespace Poklukar.Classification

universe u

section Parameters

variable {m c : ℕ}

private theorem path_degree_internal (i : Fin m) : (pathGraph (m + 2)).degree (internal i) = 2 :=
  Caterpillar.path_degree_internal (internal i) (Nat.succ_pos _) (Nat.succ_lt_succ i.isLt)

private theorem extend_eq_of_endpoints (k : Fin (m + 2) → ℕ) (h0 : k 0 = 0)
    (hl : k (Fin.last (m + 1)) = 0) : extend (k ∘ internal) = k := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [extend_zero, h0]
  · refine Fin.lastCases ?_ (fun s => ?_) j
    · have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
      rw [hlast, extend_last, hl]
    · have hi : s.castSucc.succ = internal s := Fin.ext rfl
      rw [hi, extend_internal, Function.comp_apply]

private theorem sum_extend (k : Fin m → ℕ) : (∑ i, extend k i) = ∑ i, k i := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, extend_zero]
  have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
  have hi (s : Fin m) : s.castSucc.succ = internal s := Fin.ext rfl
  simp only [hlast, hi, extend_last, extend_internal, Nat.add_zero, Nat.zero_add]

private theorem maxDegree_counts {k : Fin m → ℕ} (hd : (Graph (extend k)).maxDegree = c + 2) :
    (∀ i, k i ≤ c) ∧ ∃ i, k i = c := by
  have degInternal (i : Fin m) :
      (Graph (extend k)).degree (root (extend k) (internal i)) = 2 + k i := by
    rw [degree_root, path_degree_internal, extend_internal]
  have hcap (i) : k i ≤ c := by
    have h := (Graph (extend k)).degree_le_maxDegree (root (extend k) (internal i))
    rw [degInternal, hd] at h
    omega
  refine ⟨hcap, ?_⟩
  let : Nonempty (Trureturing.OpenProblems.BinghamCaterpillarPs3Family.Vertex (parts (extend k))) :=
    ⟨root (extend k) 0⟩
  obtain ⟨v, hv⟩ := (Graph (extend k)).exists_maximal_degree_vertex
  rw [hd] at hv
  obtain ⟨i, j⟩ := v
  refine Fin.cases (motive := fun j : Fin (extend k i + 1) =>
    c + 2 = (Graph (extend k)).degree ⟨i, j⟩ → ∃ i, k i = c) ?_ ?_ j hv
  · change _ = (Graph (extend k)).degree (root (extend k) i) → _
    refine Fin.cases (motive := fun i : Fin (m + 2) =>
      c + 2 = (Graph (extend k)).degree (root (extend k) i) → ∃ i, k i = c) ?_ (fun t => ?_) i
    · rw [degree_root, extend_zero, Nat.add_zero]
      change c + 2 = (pathGraph (m + 2)).degree 0 → _
      have h : (pathGraph (m + 2)).degree 0 ≤ 1 := (path_degree_zero (Nat.succ_pos m)).le
      omega
    · refine Fin.lastCases ?_ (fun s => ?_) t
      · have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
        rw [hlast, degree_root, extend_last, Nat.add_zero]
        change c + 2 = (pathGraph (m + 2)).degree (Fin.last (m + 1)) → _
        have h : (pathGraph (m + 2)).degree (Fin.last (m + 1)) ≤ 1 :=
          (path_degree_last (Nat.succ_pos m)).le
        omega
      · have hi : s.castSucc.succ = internal s := Fin.ext rfl
        rw [hi, degInternal]
        exact fun h => ⟨s, by omega⟩
  · intro l h
    change c + 2 = (Graph (extend k)).degree (leaf (extend k) i l) at h
    rw [degree_leaf] at h
    omega

end Parameters

section Tree

variable {V : Type u} [Fintype V] {T : SimpleGraph V}

open scoped Classical in
private theorem no_off_path_adj_start {a b x : V} (hT : T.IsTree)
    (p : T.Walk a b) (hp : p.IsPath) (hab : T.dist a b = T.diam)
    (hx : x ∉ p.support) (h : T.Adj a x) : False := by
  let : Nonempty V := ⟨a⟩
  have he : treePath hT a b = p :=
    (hT.existsUnique_path a b).unique (treePath_isPath hT a b) hp
  have hdist := edge_distance_of_notMem hT (x := b) h (by simpa only [he] using hx)
  have hbound : T.dist x b ≤ T.diam :=
    dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected)
  omega

open scoped Classical in
private theorem attachmentCounts_eq_zero_of_start {a b : V} {D : ℕ}
    (hT : T.IsTree) (p : T.Walk a b) (hp : p.IsPath) (hab : T.dist a b = T.diam)
    (P : Fin (D + 1) → V) (hs : ∀ x ∈ p.support, x ∈ Set.range P)
    (i : Fin (D + 1)) (hi : P i = a) : attachmentCounts T P i = 0 := by
  let : IsEmpty (LeafFiber T P i) := ⟨fun x =>
    no_off_path_adj_start hT p hp hab (fun hx => x.property.1 (hs x hx))
      (hi ▸ x.property.2.symm)⟩
  exact Fintype.card_of_isEmpty

open scoped Classical in
/-- Equation (2) for a tree whose chosen diametral path has only leaves off it. -/
theorem exists_caterpillar_model {a b : V} {n c : ℕ} (hT : T.IsTree)
    (p : T.Walk a b) (hp : p.IsPath) (hlen : p.length = T.diam)
    (hab : T.dist a b = T.diam) (hn : Fintype.card V = n)
    (hc : T.maxDegree = c + 2) (hoff : ∀ x ∉ p.support, T.degree x = 1) :
    ∃ (m : ℕ) (k : Fin m → ℕ),
      m + 1 = T.diam ∧ Nonempty (Graph (extend k) ≃g T) ∧
      (∀ i, k i ≤ c) ∧ (∃ i, k i = c) ∧ (∑ i, k i) = n - (m + 2) := by
  have hpos : 0 < T.diam := by
    let := hT.connected.nonempty
    obtain ⟨x, hx⟩ := T.exists_maximal_degree_vertex
    obtain ⟨y, hy⟩ := (degree_pos_iff_exists_adj T x).mp (show 0 < T.degree x by omega)
    have hd : T.dist x y ≤ T.diam := dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected)
    rw [dist_eq_one_iff_adj.mpr hy] at hd
    omega
  let m := T.diam - 1
  have hm : m + 1 = T.diam := by dsimp [m]; omega
  have hs : m + 2 = p.length + 1 := by omega
  let P : Fin (m + 2) → V := fun i => p.getVert i
  have hsupport (x : V) : x ∈ p.support ↔ x ∈ Set.range P := by
    constructor
    · intro hx
      obtain ⟨i, hi, hb⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      exact ⟨⟨i, by omega⟩, hi⟩
    · rintro ⟨i, rfl⟩
      exact p.getVert_mem_support i
  let k := attachmentCounts T P
  have e : Graph k ≃g T := by
    apply isoOfSpineLeaves hT P
    · intro i j hij
      exact Fin.ext (hp.getVert_injOn (by simp; have := i.isLt; omega)
        (by simp; have := j.isLt; omega) hij)
    · intro i j
      have hd := TreeContact.dist_getVert_eq_natDist hT p hp (i.cast hs) (j.cast hs)
      change T.dist (P i) (P j) = Nat.dist i.val j.val at hd
      rw [← dist_eq_one_iff_adj, hd, pathGraph_adj]
      unfold Nat.dist
      omega
    · exact fun x hx => hoff x (fun h => hx ((hsupport x).mp h))
  have h0 : k 0 = 0 :=
    attachmentCounts_eq_zero_of_start hT p hp hab P (fun x => (hsupport x).mp) 0 (p.getVert_zero)
  have hl : k (Fin.last (m + 1)) = 0 := by
    have hm' : m + 1 = p.length := by omega
    apply attachmentCounts_eq_zero_of_start hT p.reverse hp.reverse (by rwa [SimpleGraph.dist_comm])
      P (fun x hx => (hsupport x).mp (by simpa only [Walk.support_reverse, List.mem_reverse] using hx))
    change p.getVert (m + 1) = b
    rw [hm', Walk.getVert_length]
  let l := k ∘ internal
  have hk : extend l = k := extend_eq_of_endpoints k h0 hl
  have e' : Graph (extend l) ≃g T := hk ▸ e
  have hd : (Graph (extend l)).maxDegree = c + 2 := e'.maxDegree_eq.trans hc
  obtain ⟨hcap, hfull⟩ := maxDegree_counts hd
  have hcard := (Fintype.card_congr e'.toEquiv).trans hn
  rw [card_vertices, sum_extend] at hcard
  exact ⟨m, l, hm, ⟨e'⟩, hcap, hfull, by omega⟩

end Tree

end Poklukar.Classification
