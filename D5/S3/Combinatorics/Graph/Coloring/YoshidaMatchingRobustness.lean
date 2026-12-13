/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaMatchingRobustness
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaMatchingRobustness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Tutte]
   utility: none
   digest: A monochromatic matching of size five survives deleting a graph of maximum degree two. -/

import Mathlib.Combinatorics.SimpleGraph.Copy
import D5.S3.Combinatorics.Graph.Coloring.WellHuedTutteExposure

/-! A matching bound for the red–blue order-fourteen construction. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey

open SimpleGraph Set

variable {V : Type*}

/-- A graph on the host vertex set specifies the red edges. Its complement specifies blue. -/
def colorGraph (R : SimpleGraph V) (red : Bool) : SimpleGraph V :=
  if red then R else Rᶜ

/-- The union of `k` mutually vertex-disjoint edges. -/
def matchingGraph (k : ℕ) : SimpleGraph (Fin k × Bool) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

/-- An injective family of labeled adjacent pairs realizes a graph matching. -/
def copyOfPairs {G : SimpleGraph V} {k : ℕ} (f : Fin k × Bool ↪ V)
    (hf : ∀ i, G.Adj (f (i, false)) (f (i, true))) : Copy (matchingGraph k) G where
  toHom := ⟨f, by
    rintro ⟨i, b⟩ ⟨j, c⟩ ⟨hij, hbc⟩
    dsimp at hij hbc
    subst j
    cases b <;> cases c
    · exact (hbc rfl).elim
    · exact hf i
    · exact (hf i).symm
    · exact (hbc rfl).elim⟩
  injective' := f.injective

/-- Edges of the specified color with the deleted graph removed. -/
def availableColor (R D : SimpleGraph V) (b : Bool) : SimpleGraph V :=
  colorGraph R b \ D

/-- Select labeled distinct vertices in a finite set of sufficient cardinality. -/
theorem vertices_in [Finite V] {s : Set V} {k : ℕ} (h : k ≤ s.ncard) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ s := by
  let e := Finite.equivFinOfCardEq (Nat.card_coe_set_eq (s := s))
  refine ⟨(Fin.castLEEmb h).trans (e.symm.toEmbedding.trans (Function.Embedding.subtype _)),
    fun i => (e.symm (Fin.castLE h i)).property⟩

private theorem matching_adj (k : ℕ) (i : Fin k) :
    (matchingGraph k).Adj (i, false) (i, true) := ⟨rfl, Bool.false_ne_true⟩

private theorem copy_of_matching [Finite V] {H : SimpleGraph V} {M : H.Subgraph}
    (hm : M.IsMatching) {k : ℕ} (hk : k ≤ M.edgeSet.ncard) :
    matchingGraph k ⊑ H := by
  classical
  obtain ⟨e, he⟩ := vertices_in hk
  have ends (i : Fin k) : ∃ x y, M.Adj x y ∧ s(x, y) = e i := by
    have hi := he i
    generalize e i = edge at hi ⊢
    obtain ⟨x, y⟩ := edge
    exact ⟨x, y, hi, rfl⟩
  choose x y hadj hedge using ends
  let f : Fin k × Bool ↪ V := ⟨fun p => cond p.2 (y p.1) (x p.1), by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have hmatch {u v p q : V} (ha : M.Adj u v) (hb : M.Adj p q) (hup : u = p) :
        s(u, v) = s(p, q) := by
      subst p
      rw [hm.eq_of_adj_left ha hb]
    have hij : i = j := by
      apply e.injective
      rw [← hedge i, ← hedge j]
      cases b <;> cases c
      · exact hmatch (hadj i) (hadj j) h
      · exact (hmatch (hadj i) (hadj j).symm h).trans Sym2.eq_swap
      · exact Sym2.eq_swap.trans (hmatch (hadj i).symm (hadj j) h)
      · exact Sym2.eq_swap.trans ((hmatch (hadj i).symm (hadj j).symm h).trans Sym2.eq_swap)
    subst j
    cases b <;> cases c
    · rfl
    · exact ((hadj i).ne h).elim
    · exact ((hadj i).ne h.symm).elim
    · rfl⟩
  exact ⟨copyOfPairs f (fun i => (hadj i).adj_sub)⟩

private theorem tight_if_no_matching [Fintype V] (H : SimpleGraph V) {k : ℕ}
    (h : ¬ matchingGraph k ⊑ H) :
    ∃ A : Set V, A.ncard + Fintype.card V + 2 ≤
      (((⊤ : H.Subgraph).deleteVerts A).coe.oddComponents.ncard + 2 * k) := by
  classical
  let := Fintype.ofFinite H.Subgraph
  let S : Finset H.Subgraph := Finset.univ.filter Subgraph.IsMatching
  have hS : S.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Subgraph.IsMatching]⟩⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image S (fun M => M.edgeSet.ncard) hS
  have hm := (Finset.mem_filter.mp hM).2
  have hk : M.edgeSet.ncard < k := Nat.lt_of_not_ge (fun hk => h (copy_of_matching hm hk))
  obtain ⟨A, hA⟩ := WellHuedTutteExposure.exists_tight_odd_components H M hm rfl
    (fun N hN => hmax N (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩))
  exact ⟨A, by omega⟩

private abbrev afterDelete (H : SimpleGraph V) (A : Set V) := (⊤ : H.Subgraph).deleteVerts A

private theorem afterDelete_verts (H : SimpleGraph V) (A : Set V) :
    (afterDelete H A).verts = Aᶜ := by
  ext x
  exact and_iff_right (Set.mem_univ x)

private theorem afterDelete_ncard [Fintype V] (H : SimpleGraph V) (A : Set V) :
    Nat.card (afterDelete H A).verts + A.ncard = Fintype.card V := by
  rw [Nat.card_coe_set_eq, afterDelete_verts, add_comm, Set.ncard_add_ncard_compl,
    Nat.card_eq_fintype_card]

private theorem afterDelete_adj {H : SimpleGraph V} {A : Set V} {x y : (afterDelete H A).verts}
    (h : H.Adj x.val y.val) : (afterDelete H A).coe.Adj x y := by
  rw [Subgraph.coe_adj, Subgraph.deleteVerts_adj]
  exact ⟨Set.mem_univ _, x.2.2, Set.mem_univ _, y.2.2, h⟩

private theorem components_count_le [Finite V] (H : SimpleGraph V) (c : H.ConnectedComponent) :
    H.oddComponents.ncard ≤ c.suppᶜ.ncard + 1 := by
  classical
  let f : H.ConnectedComponent → V := fun C => C.nonempty_supp.choose
  have hf (C : H.ConnectedComponent) : H.connectedComponentMk (f C) = C :=
    C.nonempty_supp.choose_spec
  have hinj : Function.Injective f := by
    intro C C' e
    rw [← hf C, e, hf]
  have hcard := Set.ncard_le_ncard_of_injOn f
    (s := H.oddComponents \ {c}) (t := c.suppᶜ)
    (fun C hC hc => hC.2 ((hf C).symm.trans hc)) hinj.injOn
  exact (Set.ncard_le_ncard_sdiff_add_ncard H.oddComponents {c}).trans (by simpa using hcard)

private theorem components_count_le_vertices [Finite V] (H : SimpleGraph V) :
    H.oddComponents.ncard ≤ Nat.card V := by
  classical
  let f : H.oddComponents → V := fun C => C.val.nonempty_supp.choose
  rw [← Nat.card_coe_set_eq]
  apply Nat.card_le_card_of_injective f
  intro C C' he
  apply Subtype.ext
  have h₁ : H.connectedComponentMk (f C) = C.val := C.val.nonempty_supp.choose_spec
  have h₂ : H.connectedComponentMk (f C') = C'.val := C'.val.nonempty_supp.choose_spec
  rw [← h₁, he, h₂]

private theorem components_count_mul [Finite V] (H : SimpleGraph V) {m : ℕ}
    (hsize : ∀ c : H.ConnectedComponent, m ≤ c.supp.ncard) :
    H.oddComponents.ncard * m ≤ Nat.card V := by
  classical
  choose f hf using fun c : H.oddComponents => vertices_in (hsize c.val)
  rw [← Nat.card_coe_set_eq, ← Nat.card_fin (n := m), ← Nat.card_prod]
  apply Nat.card_le_card_of_injective (fun p : H.oddComponents × Fin m => f p.1 p.2)
  rintro ⟨c, i⟩ ⟨d, j⟩ e
  change f c i = f d j at e
  have hc : c = d := Subtype.ext (c.val.eq_of_common_vertex (hf c i) (e ▸ hf d j))
  subst d
  exact Prod.ext rfl ((f c).injective e)

private theorem neighbor_delete_card [Finite V] (H : SimpleGraph V) (A : Set V)
    (x : (afterDelete H A).verts) :
    (H.neighborSet x.val).ncard ≤ ((afterDelete H A).coe.neighborSet x).ncard + A.ncard := by
  have h := Set.ncard_le_ncard_sdiff_add_ncard (H.neighborSet x.val) A
  have he : (H.neighborSet x.val) \ A =
      Subtype.val '' ((afterDelete H A).coe.neighborSet x) := by
    ext y
    constructor
    · intro hy
      exact ⟨⟨y, by simpa [afterDelete_verts] using hy.2⟩, afterDelete_adj hy.1, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(afterDelete H A).adj_sub hy, by simpa [afterDelete_verts] using y.2⟩
  rwa [he, Set.ncard_image_of_injective _ Subtype.val_injective] at h

private theorem fiveMatching_of_minDegree [Fintype V] (H : SimpleGraph V)
    (hn : 10 ≤ Fintype.card V) (hd : ∀ x, 5 ≤ (H.neighborSet x).ncard) :
    matchingGraph 5 ⊑ H := by
  classical
  by_contra h
  obtain ⟨A, hA⟩ := tight_if_no_matching H h
  let G := (afterDelete H A).coe
  have hnA := afterDelete_ncard H A
  have hq := components_count_le_vertices G
  change A.ncard + Fintype.card V + 2 ≤ G.oddComponents.ncard + 2 * 5 at hA
  have hs : A.ncard ≤ 4 := by omega
  have hsize (c : G.ConnectedComponent) : 6 - A.ncard ≤ c.supp.ncard := by
    obtain ⟨x, hx⟩ := c.nonempty_supp
    have hsd : insert x (G.neighborSet x) ⊆ c.supp := by
      intro y hy
      rcases hy with rfl | hy
      · exact hx
      · exact (c.mem_supp_congr_adj (show G.Adj x y from hy)).mp hx
    have hle := Set.ncard_le_ncard hsd
    rw [Set.ncard_insert_of_notMem (by simp)] at hle
    have hh := neighbor_delete_card H A x
    change (H.neighborSet x.val).ncard ≤ (G.neighborSet x).ncard + A.ncard at hh
    have hh' := hd x.val
    omega
  have hmul := components_count_mul G hsize
  have hcases : A.ncard = 0 ∨ A.ncard = 1 ∨ A.ncard = 2 ∨ A.ncard = 3 ∨ A.ncard = 4 := by omega
  rcases hcases with hsa | hsa | hsa | hsa | hsa <;>
    simp only [hsa, Nat.reduceSub] at hmul <;> omega

private theorem matchingAcross [Finite V] (H : SimpleGraph V) {k : ℕ} {s t : Set V}
    (hst : Disjoint s t) (hs : k ≤ s.ncard)
    (h : ∀ x ∈ s, k ≤ (t ∩ H.neighborSet x).ncard) :
    matchingGraph k ⊑ H := by
  obtain ⟨e, he⟩ := vertices_in hs
  have aux : ∀ (j : ℕ) (hj : j ≤ k),
      ∃ f : Fin j ↪ V, (∀ i, f i ∈ t) ∧
        ∀ i : Fin j, H.Adj (e (Fin.castLE hj i)) (f i) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨⟨Fin.elim0, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩
    | succ j ih =>
      intro hj
      obtain ⟨f, hft, hfa⟩ := ih (Nat.le_of_succ_le hj)
      let x := e (Fin.castLE hj (Fin.last j))
      have hx := h x (he _)
      have hcard : (Set.range f).ncard = j := by rw [Set.ncard_range_of_injective f.injective]; simp
      have hn : ¬ t ∩ H.neighborSet x ⊆ Set.range f := fun hsub => by
        have hle := Set.ncard_le_ncard hsub
        omega
      obtain ⟨y, hy, hyf⟩ := Set.not_subset.mp hn
      let g : Fin (j + 1) ↪ V := ⟨Fin.lastCases y f, by
        intro i l
        refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun l => ?_) l
        · exact fun _ => rfl
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          exact fun h => (hyf ⟨l, h.symm⟩).elim
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          exact fun h => (hyf ⟨i, h⟩).elim
        · simp only [Fin.lastCases_castSucc]
          exact fun h => congrArg Fin.castSucc (f.injective h)⟩
      refine ⟨g, fun i => ?_, fun i => ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · change Fin.lastCases y f (Fin.last j) ∈ t
          rw [Fin.lastCases_last]
          exact hy.1
        · change Fin.lastCases y f i.castSucc ∈ t
          rw [Fin.lastCases_castSucc]
          exact hft i
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · change H.Adj x (Fin.lastCases y f (Fin.last j))
          rw [Fin.lastCases_last]
          exact hy.2
        · change H.Adj (e (Fin.castLE (Nat.le_of_succ_le hj) i)) (Fin.lastCases y f i.castSucc)
          rw [Fin.lastCases_castSucc]
          exact hfa i
  obtain ⟨f, hf, hfa⟩ := aux k le_rfl
  let g : Fin k × Bool ↪ V := ⟨fun p => cond p.2 (f p.1) (e p.1), by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    cases b <;> cases c
    · exact Prod.ext (e.injective h) rfl
    · exact (Set.disjoint_left.mp hst (he i) ((show e i = f j from h) ▸ hf j)).elim
    · exact (Set.disjoint_left.mp hst (he j) ((show f i = e j from h) ▸ hf i)).elim
    · exact Prod.ext (f.injective h) rfl⟩
  exact ⟨copyOfPairs g (fun i => hfa i)⟩

/-- If every vertex loses at most two incident edges, a red–blue coloring on fourteen
vertices still contains a monochromatic five-edge matching. -/
theorem fiveMatching_after_degree_two (R D : SimpleGraph (Fin 14))
    (hD : ∀ v, (D.neighborSet v).ncard ≤ 2) :
    ∃ b, matchingGraph 5 ⊑ availableColor R D b := by
  classical
  by_cases hr : matchingGraph 5 ⊑ availableColor R D true
  · exact ⟨true, hr⟩
  let H := availableColor R D true
  obtain ⟨A, hA⟩ := tight_if_no_matching H hr
  let S := (afterDelete H A).verts
  let G := (afterDelete H A).coe
  let B := (availableColor R D false).induce S
  have hn : Nat.card S + A.ncard = 14 := by
    have h := afterDelete_ncard H A
    rw [Fintype.card_fin] at h
    exact h
  have hq : G.oddComponents.ncard ≤ Nat.card S := components_count_le_vertices G
  change A.ncard + Fintype.card (Fin 14) + 2 ≤ G.oddComponents.ncard + 2 * 5 at hA
  rw [Fintype.card_fin] at hA
  have hs : A.ncard ≤ 4 := by omega
  have hR (x y : S) (hne : G.connectedComponentMk x ≠ G.connectedComponentMk y)
      (hd : ¬D.Adj x.val y.val) : ¬R.Adj x.val y.val :=
    fun h => hne (ConnectedComponent.connectedComponentMk_eq_of_adj (afterDelete_adj ⟨h, hd⟩))
  have away (x : S) (t : Set S)
      (ht : ∀ y ∈ t, G.connectedComponentMk x ≠ G.connectedComponentMk y) :
      t.ncard ≤ (t ∩ B.neighborSet x).ncard + 2 := by
    let D' := D.induce S
    have he : (D'.neighborSet x).ncard ≤ 2 := by
      have hsub : Subtype.val '' D'.neighborSet x ⊆ D.neighborSet x.val := by
        rintro _ ⟨y, hy, rfl⟩
        exact hy
      have hle := Set.ncard_le_ncard hsub
      rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hle
      exact hle.trans (hD _)
    have hsub : t \ D'.neighborSet x ⊆ t ∩ B.neighborSet x := by
      rintro y ⟨hy, hd⟩
      have hne : x ≠ y := fun h => ht y hy (congrArg G.connectedComponentMk h)
      exact ⟨hy, ⟨fun h => hne (Subtype.ext h), hR x y (ht y hy) hd⟩, hd⟩
    exact (Set.ncard_le_ncard_sdiff_add_ncard t (D'.neighborSet x)).trans
      (Nat.add_le_add (Set.ncard_le_ncard hsub) he)
  by_cases hbig : ∃ c : G.ConnectedComponent, Nat.card S < c.supp.ncard + 7
  · obtain ⟨c, hc⟩ := hbig
    have hcount := components_count_le G c
    have hpart : c.supp.ncard + c.suppᶜ.ncard = Nat.card S := Set.ncard_add_ncard_compl _
    have hc7 : 7 ≤ c.supp.ncard := by omega
    have ho5 : 5 ≤ c.suppᶜ.ncard := by omega
    have hb := matchingAcross B (show Disjoint c.suppᶜ c.supp from disjoint_compl_left) ho5 (fun x hx => ?_)
    · exact ⟨false, hb.trans ⟨Copy.induce _ _⟩⟩
    · have h := away x c.supp (fun y hy e => hx (by simpa only [ConnectedComponent.mem_supp_iff,
        e] using hy))
      omega
  · have hd (x : S) : 5 ≤ (B.neighborSet x).ncard := by
      let c := G.connectedComponentMk x
      have ht : ∀ y ∈ c.suppᶜ, G.connectedComponentMk x ≠ G.connectedComponentMk y :=
        fun y hy e => hy e.symm
      have ha := away x c.suppᶜ ht
      have he := Set.ncard_le_ncard (Set.inter_subset_right (s := c.suppᶜ) (t := B.neighborSet x))
      have hp : c.supp.ncard + c.suppᶜ.ncard = Nat.card S := Set.ncard_add_ncard_compl _
      have hc : c.supp.ncard + 7 ≤ Nat.card S := Nat.le_of_not_gt (fun h => hbig ⟨c, h⟩)
      omega
    let := Fintype.ofFinite S
    have hb := fiveMatching_of_minDegree B (by rw [← Nat.card_eq_fintype_card]; omega) hd
    exact ⟨false, hb.trans ⟨Copy.induce _ _⟩⟩

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey
