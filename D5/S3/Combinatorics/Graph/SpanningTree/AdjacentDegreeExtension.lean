/- GID: D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtension
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtension
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: One-vertex augmentation for spanning trees with bounded adjacent degree sums. -/

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.Hall.Finite

/-! # One-vertex extensions of trees with bounded adjacent degree sums -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension

open SimpleGraph Finset
open scoped Classical

variable {V : Type*}

noncomputable local instance (priority := 2000) (G : SimpleGraph V) :
    DecidableRel G.Adj := Classical.decRel _

/-- The bound is on degrees in the tree, evaluated only at its edges. -/
def AdjacentDegreeBound [Fintype V] (k : ℕ) (T : SimpleGraph V) : Prop :=
  ∀ ⦃a b⦄, T.Adj a b → T.degree a + T.degree b ≤ k + 2

private theorem degree_sup_edge [Fintype V] (G : SimpleGraph V) {a b : V}
    (hab : a ≠ b) (hn : ¬G.Adj a b) (v : V) :
    (G ⊔ edge a b).degree v = G.degree v + if v = a ∨ v = b then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_sup, ← card_neighborFinset_eq_degree]
  by_cases hva : v = a
  · subst v
    have h : (edge a b).neighborFinset a = {b} := by
      ext x
      simp [edge_adj, eq_comm]
      grind
    rw [h, union_singleton, card_insert_of_notMem (by simpa using hn)]
    simp
  · by_cases hvb : v = b
    · subst v
      have h : (edge a b).neighborFinset b = {a} := by
        ext x
        simp [edge_adj, hab.symm, eq_comm]
        grind
      rw [h, union_singleton, card_insert_of_notMem (by simpa [adj_comm] using hn)]
      simp
    · have h : (edge a b).neighborFinset v = ∅ := by
        ext x
        simp [edge_adj, hva, hvb]
      simp [h, hva, hvb]

private theorem degree_delete_edge [Fintype V] (G : SimpleGraph V) {a b : V}
    (hab : G.Adj a b) (v : V) :
    (G.deleteEdges {s(a, b)}).degree v + (if v = a ∨ v = b then 1 else 0) = G.degree v := by
  have hg : G.deleteEdges {s(a, b)} ⊔ edge a b = G := by
    ext i j
    simp only [sup_adj, deleteEdges_adj, Set.mem_singleton_iff, adj_edge, Sym2.eq_iff]
    constructor
    · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
      · exact h.1
      · exact hab
      · exact hab.symm
    · intro h
      by_cases h' : a = i ∧ b = j ∨ a = j ∧ b = i
      · exact Or.inr ⟨h', h.ne⟩
      · exact Or.inl ⟨h, by simpa [eq_comm, or_comm, and_comm] using h'⟩
  have hd := degree_sup_edge (G.deleteEdges {s(a,b)}) hab.ne (by simp) v
  simpa only [← ncard_neighborSet, hg] using hd.symm

private theorem reachable_of_replacement {A B : SimpleGraph V}
    (h : ∀ ⦃a b⦄, A.Adj a b → B.Reachable a b) {a b : V}
    (hab : A.Reachable a b) : B.Reachable a b := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact Reachable.rfl
  | cons hab _ ih => exact (h hab).trans ih

private theorem isTree_replace_edge {G : SimpleGraph V} (hG : G.IsTree) {a b c : V}
    (hab : G.Adj a b) (hac : (G.deleteEdges {s(a, b)}).Reachable a c) :
    (G.deleteEdges {s(a, b)} ⊔ edge c b).IsTree := by
  let D := G.deleteEdges {s(a, b)}
  let R := D ⊔ edge c b
  have hbridge := (isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic) hab
  have hcb : ¬D.Reachable c b := fun h => hbridge (hac.trans h)
  have hne : c ≠ b := fun h => hcb (h ▸ Reachable.rfl)
  have hnew : R.Adj c b := Or.inr ((edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
  have hrepl : ∀ ⦃i j⦄, G.Adj i j → R.Reachable i j := by
    intro i j hij
    by_cases he : s(i, j) = s(a, b)
    · have hr : R.Reachable a b := (hac.mono le_sup_left).trans hnew.reachable
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hr
      · exact hr.symm
    · exact (show R.Adj i j from Or.inl (deleteEdges_adj.mpr ⟨hij, he⟩)).reachable
  exact {
    preconnected := fun i j => reachable_of_replacement hrepl (hG.connected.preconnected i j)
    nonempty := hG.connected.nonempty
    isAcyclic := (hG.isAcyclic.anti (deleteEdges_le _)).sup_edge_of_not_reachable hcb }

private abbrev liftOld (T : SimpleGraph V) : SimpleGraph (Option V) :=
  T.map Function.Embedding.some

private theorem liftOld_adj_some {T : SimpleGraph V} {a b : V} :
    (liftOld T).Adj (some a) (some b) ↔ T.Adj a b := map_adj_apply

private theorem liftOld_not_adj_none (T : SimpleGraph V) (v : Option V) :
    ¬ (liftOld T).Adj none v := by
  rw [show (liftOld T).Adj none v ↔ _ from map_adj Function.Embedding.some T none v]
  simp

private theorem degree_liftOld_none [Fintype V] (T : SimpleGraph V) :
    (liftOld T).degree none = 0 :=
  Nat.eq_zero_of_not_pos (fun h => by
    obtain ⟨v, hv⟩ := ((liftOld T).degree_pos_iff_exists_adj none).mp h
    exact liftOld_not_adj_none T v hv)

private theorem degree_liftOld_some [Fintype V] (T : SimpleGraph V) (v : V) :
    (liftOld T).degree (some v) = T.degree v :=
  T.degree_map_apply Function.Embedding.some v

private theorem edge_none_some (s : V) : (edge none (some s)).Adj none (some s) :=
  (edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, by simp⟩

private theorem isTree_attach [Finite V] (T : SimpleGraph V) (hT : T.IsTree) (s : V) :
    (liftOld T ⊔ edge none (some s)).IsTree := by
  let := Fintype.ofFinite V
  let R := liftOld T ⊔ edge none (some s)
  have hold (v : V) : R.Reachable (some s) (some v) := by
    obtain ⟨p⟩ := hT.connected.preconnected s v
    let f : T →g liftOld T := (SimpleGraph.Embedding.map Function.Embedding.some T).toHom
    have hp : (liftOld T).Reachable (some s) (some v) := (p.map f).reachable
    exact hp.mono le_sup_left
  have hw : R.Reachable (some s) none :=
    (show R.Adj none (some s) from Or.inr (edge_none_some s)).reachable.symm
  have hr (v : Option V) : R.Reachable (some s) v := by
    cases v
    · exact hw
    · exact hold _
  have hR : R.Connected := { preconnected := fun i j => (hr i).symm.trans (hr j) }
  refine isTree_iff_connected_and_card.mpr ⟨hR, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    Fintype.card_option, card_edgeFinset_sup_edge (liftOld T) (liftOld_not_adj_none T _) (by simp)]
  have hm := card_edgeFinset_map Function.Embedding.some T
  rw [show #(liftOld T).edgeFinset = #T.edgeFinset from by
    simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using hm, hT.card_edgeFinset]

private theorem degree_attach_some [Fintype V] (T : SimpleGraph V) (s v : V) :
    (liftOld T ⊔ edge none (some s)).degree (some v) =
      T.degree v + if v = s then 1 else 0 := by
  rw [degree_sup_edge _ (by simp) (liftOld_not_adj_none T (some s)), degree_liftOld_some]
  simp

private theorem degree_attach_none [Fintype V] (T : SimpleGraph V) (s : V) :
    (liftOld T ⊔ edge none (some s)).degree none = 1 := by
  rw [degree_sup_edge _ (by simp) (liftOld_not_adj_none T (some s)), degree_liftOld_none]
  simp

private theorem attach_le {T : SimpleGraph V} {H : SimpleGraph (Option V)}
    (hTH : liftOld T ≤ H) {s : V} (hs : H.Adj none (some s)) :
    liftOld T ⊔ edge none (some s) ≤ H :=
  sup_le hTH ((edge_le_iff (G := H)).mpr (Or.inr hs))

/-- If attaching the new vertex at an old neighbor cannot preserve the bound, that
neighbor lies on an old edge whose degree sum is exactly the bound. -/
theorem attach_forces_tight [Fintype V] {T : SimpleGraph V}
    {H : SimpleGraph (Option V)} {k : ℕ}
    (hT : T.IsTree) (hTH : T.map Function.Embedding.some ≤ H) (hdeg : ∀ v, T.degree v ≤ k)
    (hbound : AdjacentDegreeBound k T)
    (hno : ¬ ∃ R ≤ H, R.IsTree ∧ AdjacentDegreeBound k R)
    {s : V} (hs : H.Adj none (some s)) :
    ∃ u, T.Adj s u ∧ T.degree s + T.degree u = k + 2 := by
  by_contra! h
  let R := liftOld T ⊔ edge none (some s)
  apply hno ⟨R, attach_le hTH hs, isTree_attach T hT s, ?_⟩
  have hw (v : V) (hv : R.Adj none (some v)) : R.degree none + R.degree (some v) ≤ k + 2 := by
    have hv' : v = s := by
      rcases hv with hv | hv
      · exact (liftOld_not_adj_none T _ hv).elim
      · simpa [edge_adj] using hv
    subst v
    rw [degree_attach_none, degree_attach_some, ite_eq_left rfl]
    have := hdeg s
    omega
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => exact (hij.ne rfl).elim
    | some v => exact hw v hij
  | some a =>
    cases j with
    | none => simpa [Nat.add_comm] using hw a hij.symm
    | some b =>
      have hab : T.Adj a b := by
        rcases hij with hij | hij
        · exact liftOld_adj_some.mp hij
        · simp [edge_adj] at hij
      rw [degree_attach_some, degree_attach_some]
      have hd := hbound hab
      by_cases ha : a = s
      · subst a
        have hn := h b hab
        have hne := hab.ne.symm
        simp [hne]
        omega
      · by_cases hb : b = s
        · subst b
          have hn := h a hab.symm
          simp [ha]
          omega
        · simpa [ha, hb] using hd

private theorem extension_by_exchange [Fintype V] {T : SimpleGraph V}
    {H : SimpleGraph (Option V)} {k : ℕ}
    (hT : T.IsTree) (hTH : liftOld T ≤ H) (hdeg : ∀ v, T.degree v ≤ k)
    (hbound : AdjacentDegreeBound k T)
    {s u x : V} (hs : H.Adj none (some s)) (hx : H.Adj none (some x))
    (hux : T.Adj u x) (hsx : s ≠ x)
    (hmove : s = u ∨
      (T.Adj s u ∧ T.degree s < k ∧ ∀ v, T.Adj s v → v ≠ u →
        T.degree s + T.degree v < k + 2)) :
    ∃ R ≤ H, R.IsTree ∧ AdjacentDegreeBound k R := by
  let A := liftOld T ⊔ edge none (some s)
  let D := A.deleteEdges {s(some u, some x)}
  let R := D ⊔ edge none (some x)
  have hA : A ≤ H := attach_le hTH hs
  have he : A.Adj (some u) (some x) := Or.inl (liftOld_adj_some.mpr hux)
  have hws : D.Adj none (some s) := deleteEdges_adj.mpr
    ⟨Or.inr (edge_none_some s), by simp⟩
  have hreach : D.Reachable (some u) none := by
    rcases hmove with rfl | ⟨hsu, _, _⟩
    · exact hws.symm.reachable
    · have hstep : D.Adj (some u) (some s) := deleteEdges_adj.mpr
        ⟨Or.inl (liftOld_adj_some.mpr hsu.symm), by simp [hsx, hux.ne]⟩
      exact hstep.reachable.trans hws.symm.reachable
  have htree : R.IsTree := isTree_replace_edge (isTree_attach T hT s) he hreach
  have hn : ¬D.Adj none (some x) := by
    intro h
    rcases (deleteEdges_adj.mp h).1 with h | h
    · exact liftOld_not_adj_none T _ h
    · have hxs : x = s := by simpa [edge_adj] using h
      exact hsx hxs.symm
  refine ⟨R, sup_le ((deleteEdges_le _).trans hA) ((edge_le_iff (G := H)).mpr
    (Or.inr hx)), htree, ?_⟩
  have hdnone : R.degree none = 2 := by
    have hr := degree_sup_edge D (by simp : (none : Option V) ≠ some x) hn none
    have hd := degree_delete_edge A he none
    have ha := degree_attach_none T s
    change R.degree none = D.degree none + _ at hr
    change D.degree none + _ = A.degree none at hd
    change A.degree none = 1 at ha
    simp at hr hd
    omega
  have hd (v : V) : R.degree (some v) + (if v = u then 1 else 0) =
      T.degree v + (if v = s then 1 else 0) := by
    have hr := degree_sup_edge D (by simp) hn (some v)
    have ht := degree_delete_edge A he (some v)
    have ha := degree_attach_some T s v
    change R.degree (some v) = D.degree (some v) + _ at hr
    change D.degree (some v) + _ = A.degree (some v) at ht
    change A.degree (some v) = _ at ha
    simp only [Option.some_ne_none, Option.some.injEq, false_or] at hr ht
    by_cases hv : v = x
    · subst v
      simp [hux.ne.symm, hsx.symm] at hr ht ha ⊢
      omega
    · simp [hv] at hr ht
      omega
  have hnew (v : V) (hv : R.Adj none (some v)) : R.degree none + R.degree (some v) ≤ k + 2 := by
    have heither : v = s ∨ v = x := by
      rcases hv with hv | hv
      · rcases (deleteEdges_adj.mp hv).1 with hv | hv
        · exact (liftOld_not_adj_none T _ hv).elim
        · exact Or.inl (by simpa [edge_adj] using hv)
      · exact Or.inr (by simpa [edge_adj] using hv)
    rw [hdnone]
    rcases heither with hvs | hvx
    · subst v
      have hh := hd s
      have hsdeg := hdeg s
      rcases hmove with rfl | ⟨hsu, hlow, _⟩
      · simp at hh
        omega
      · simp [hsu.ne] at hh
        omega
    · subst v
      have hh := hd x
      have hxdeg := hdeg x
      simp [hux.ne.symm, hsx.symm] at hh
      omega
  have hold (a b : V) (hab : T.Adj a b) :
      R.degree (some a) + R.degree (some b) ≤ k + 2 := by
    have ha := hd a
    have hb := hd b
    have hsum := hbound hab
    rcases hmove with rfl | ⟨hsu, _, hslack⟩
    · have h (v : V) : R.degree (some v) = T.degree v := Nat.add_right_cancel (hd v)
      rw [h, h]
      exact hsum
    · by_cases has : a = s
      · subst a
        have hn := hab.ne.symm
        simp [hn, hsu.ne] at ha hb
        by_cases hbu : b = u
        · subst b
          simp at hb
          omega
        · have hlt := hslack b hab hbu
          omega
      · by_cases hbs : b = s
        · subst b
          simp [has, hsu.ne] at ha hb
          by_cases hau : a = u
          · subst a
            simp at ha
            omega
          · have hlt := hslack a hab.symm hau
            omega
        · simp [has, hbs] at ha hb
          omega
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => exact (hab.ne rfl).elim
    | some v => exact hnew v hab
  | some a =>
    cases b with
    | none => simpa [Nat.add_comm] using hnew a hab.symm
    | some b =>
      apply hold a b
      rcases hab with hab | hab
      · rcases (deleteEdges_adj.mp hab).1 with hab | hab
        · exact liftOld_adj_some.mp hab
        · simp [edge_adj] at hab
      · simp [edge_adj] at hab

private theorem card_edges_inside_le [Fintype V] {T : SimpleGraph V} (hT : T.IsAcyclic)
    (X : Finset V) : #{e ∈ T.edgeFinset | e.toFinset ⊆ X} ≤ #X := by
  by_cases hX : X.Nonempty
  · rw [T.card_filter_edgeFinset_toFinset_subset X]
    have : Nonempty (↑(X : Set V)) := hX.to_subtype
    obtain ⟨R, hR, _, ht⟩ := (connected_top (V := ↑(X : Set V))).exists_isTree_le_of_le_of_isAcyclic
      (H := T.induce (X : Set V)) le_top (hT.induce (X : Set V))
    have hm := Finset.card_le_card (edgeFinset_mono hR)
    have hc := ht.card_edgeFinset
    have hc' : Nat.card (↑(X : Set V)) = #X := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_of_subtype X (fun _ => Iff.rfl)
    have hcard : Fintype.card (↑(X : Set V)) = #X :=
      (Nat.card_eq_fintype_card (α := ↑(X : Set V))).symm.trans hc'
    calc
      _ ≤ #R.edgeFinset := by
        simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using hm
      _ ≤ #X := by omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX]
    rw [Finset.card_empty, Nat.le_zero, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨a, b⟩ he
    exact Finset.notMem_empty a
      ((Finset.mem_filter.mp he).2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b)))

private theorem card_le_biUnion_of_two_neighbors [Finite V] {T : SimpleGraph V}
    (hT : T.IsAcyclic) (B : Finset V) (N : V → Finset V)
    (hcard : ∀ s ∈ B, 2 ≤ #(N s))
    (hN : ∀ s ∈ B, ∀ u ∈ N s, T.Adj s u ∧ u ∉ B) :
    #B ≤ #(B.biUnion N) := by
  let := Fintype.ofFinite V
  let P := B.sigma N
  let X := B ∪ B.biUnion N
  have hp : 2 * #B ≤ #P := by
    rw [Finset.card_sigma, mul_comm, ← Finset.sum_const_nat (s := B) (f := fun _ => 2)
      (fun _ _ => rfl)]
    exact Finset.sum_le_sum hcard
  have he : #P ≤ #{e ∈ T.edgeFinset | e.toFinset ⊆ X} := by
    apply Finset.card_le_card_of_injOn (fun p : Σ _ : V, V => s(p.1, p.2))
    · intro p hp
      obtain ⟨hs, hu⟩ := Finset.mem_sigma.mp hp
      refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (hN _ hs _ hu).1, ?_⟩
      rw [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨Finset.mem_union_left _ hs,
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hs, hu⟩)⟩
    · rintro ⟨s, u⟩ hs ⟨t, v⟩ ht h
      obtain ⟨hs, hu⟩ := Finset.mem_sigma.mp hs
      obtain ⟨ht, _⟩ := Finset.mem_sigma.mp ht
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
      · rfl
      · exact ((hN _ hs _ hu).2 ht).elim
  have hf := card_edges_inside_le hT X
  have hx : #X ≤ #B + #(B.biUnion N) := Finset.card_union_le _ _
  omega

private theorem private_neighbors_hall [Finite V] {T : SimpleGraph V} (hT : T.IsAcyclic)
    (L : Finset V) (N : V → Finset V)
    (hpos : ∀ s ∈ L, (N s).Nonempty)
    (hN : ∀ s ∈ L, ∀ u ∈ N s, T.Adj s u ∧ u ∉ L)
    (hprivate : ∀ s ∈ L, ∀ u, N s = {u} → ∀ t ∈ L, u ∈ N t → s = t) :
    ∃ f : (↑L : Type _) → V, Function.Injective f ∧ ∀ s : (↑L : Type _), f s ∈ N s := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun s : (↑L : Type _) => N s)).mp
  intro C
  let A := C.map ⟨Subtype.val, Subtype.val_injective⟩
  have hAC : #A = #C := Finset.card_map _
  have hAL : A ⊆ L := by
    intro s hs
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hs
    exact x.property
  have hCN : (C.biUnion fun s : (↑L : Type _) => N s) = A.biUnion N := by
    ext u
    simp [A]
  let B := A.filter fun s => 2 ≤ #(N s)
  let D := A.filter fun s => ¬2 ≤ #(N s)
  have hDA : D ⊆ A := Finset.filter_subset _ _
  have hBA : B ⊆ A := Finset.filter_subset _ _
  have hD (s : V) (hs : s ∈ D) : ∃ u, N s = {u} := by
    apply Finset.card_eq_one.mp
    have hp := Finset.card_pos.mpr (hpos s (hAL (hDA hs)))
    have hn := (Finset.mem_filter.mp hs).2
    omega
  have hseparate {s t : V} (hs : s ∈ D) (ht : t ∈ A) (hst : s ≠ t) :
      Disjoint (N s) (N t) := by
    obtain ⟨u, hu⟩ := hD s hs
    refine Finset.disjoint_left.mpr fun x hxs hxt => ?_
    rw [hu, Finset.mem_singleton] at hxs
    subst x
    exact hst (hprivate s (hAL (hDA hs)) u hu t (hAL ht) hxt)
  have hDcount : #(D.biUnion N) = #D := by
    rw [Finset.card_biUnion (fun _ hs _ ht hst => hseparate hs (hDA ht) hst)]
    exact (Finset.sum_const_nat fun s hs => Finset.card_eq_one.mpr (hD s hs)).trans (by simp)
  have hBcount : #B ≤ #(B.biUnion N) :=
    card_le_biUnion_of_two_neighbors hT B N (fun _ hs => (Finset.mem_filter.mp hs).2)
      (fun s hs u hu => let h := hN s (hAL (hBA hs)) u hu
        ⟨h.1, fun huB => h.2 (hAL (hBA huB))⟩)
  have hdis : Disjoint (D.biUnion N) (B.biUnion N) := by
    refine Finset.disjoint_left.mpr fun u huD huB => ?_
    obtain ⟨s, hs, hus⟩ := Finset.mem_biUnion.mp huD
    obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp huB
    have hst : s ≠ t := fun h => (Finset.mem_filter.mp hs).2 (h ▸ (Finset.mem_filter.mp ht).2)
    exact Finset.disjoint_left.mp (hseparate hs (hBA ht) hst) hus hut
  have hparts : D ∪ B = A := by
    ext s
    simp only [Finset.mem_union, Finset.mem_filter, D, B]
    tauto
  have hcardA : #D + #B = #A := by
    rw [Finset.card_filter_add_card_filter_not (s := A) (p := fun s => 2 ≤ #(N s)) |>.symm]
    exact Nat.add_comm _ _
  rw [hCN, ← hAC, ← hparts, Finset.union_biUnion, Finset.card_union_of_disjoint hdis, hDcount]
  rw [hparts]
  omega

private theorem sum_degrees_le_edges_add_inside [Fintype V] (T : SimpleGraph V)
    (X : Finset V) :
    ∑ v ∈ X, T.degree v ≤ #T.edgeFinset + #{e ∈ T.edgeFinset | e.toFinset ⊆ X} := by
  let D := (Finset.univ : Finset T.Dart).filter fun d => d.fst ∈ X
  have hfst : ∑ v ∈ X, T.degree v = #D := by
    simp_rw [← T.dart_fst_fiber_card_eq_degree]
    exact Finset.sum_card_fiberwise_eq_card_filter _ X (fun d : T.Dart => d.fst)
  rw [hfst, Finset.card_eq_sum_card_fiberwise (f := Dart.edge)
    (t := T.edgeFinset) (fun d _ => mem_edgeFinset.mpr d.edge_mem)]
  rw [show #{e ∈ T.edgeFinset | e.toFinset ⊆ X} =
      ∑ e ∈ T.edgeFinset, if e.toFinset ⊆ X then 1 else 0 from
      Finset.natCast_card_filter (R := ℕ) _ _, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  by_cases hx : e.toFinset ⊆ X
  · simp only [hx, ite_true, one_add_one_eq_two]
    rw [← T.dart_edge_fiber_card e (mem_edgeFinset.mp he)]
    exact Finset.card_le_card fun d hd => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩
  · simp only [hx, ite_false, add_zero]
    apply Finset.card_le_one_iff.mpr
    intro d₁ d₂ hd₁ hd₂
    obtain ⟨hd₁, he₁⟩ := Finset.mem_filter.mp hd₁
    obtain ⟨hd₂, he₂⟩ := Finset.mem_filter.mp hd₂
    rcases (dart_edge_eq_iff d₁ d₂).mp (he₁.trans he₂.symm) with h | h
    · exact h
    · exfalso
      apply hx
      have h₁ := (Finset.mem_filter.mp hd₁).2
      have h₂ := (Finset.mem_filter.mp hd₂).2
      rw [h] at h₁
      rw [← he₂]
      change s(d₂.fst, d₂.snd).toFinset ⊆ X
      rw [Sym2.toFinset_mk_eq]
      exact Finset.insert_subset_iff.mpr ⟨h₂, Finset.singleton_subset_iff.mpr h₁⟩

/-- If a tree of maximum degree at most `k` cannot be extended by one vertex while
preserving the adjacent-degree bound, the new vertex has at most `(|V| - 1) / k`
old neighbors for positive `k`. -/
theorem mul_card_neighbors_le_of_no_extension [Fintype V] {T : SimpleGraph V}
    {H : SimpleGraph (Option V)} {k : ℕ}
    (hT : T.IsTree) (hTH : T.map Function.Embedding.some ≤ H)
    (hdeg : ∀ v, T.degree v ≤ k) (hbound : AdjacentDegreeBound k T)
    (hno : ¬ ∃ R ≤ H, R.IsTree ∧ AdjacentDegreeBound k R) :
    k * #(Finset.univ.filter fun v => H.Adj none (some v)) ≤ Fintype.card V - 1 := by
  let S := Finset.univ.filter fun v => H.Adj none (some v)
  let L := S.filter fun s => T.degree s < k
  let N := fun s => Finset.univ.filter fun u => T.Adj s u ∧ T.degree s + T.degree u = k + 2
  have hS (s : V) : s ∈ S ↔ H.Adj none (some s) := by simp [S]
  have hL (s : V) : s ∈ L ↔ s ∈ S ∧ T.degree s < k := Finset.mem_filter
  have hN (s u : V) : u ∈ N s ↔ T.Adj s u ∧ T.degree s + T.degree u = k + 2 := by simp [N]
  have hind {s t : V} (hs : s ∈ S) (ht : t ∈ S) (hst : T.Adj s t) : False :=
    hno (extension_by_exchange hT hTH hdeg hbound ((hS s).mp hs) ((hS t).mp ht)
      hst hst.ne (Or.inl rfl))
  have hpos (s : V) (hs : s ∈ S) : (N s).Nonempty := by
    obtain ⟨u, hu⟩ := attach_forces_tight hT hTH hdeg hbound hno ((hS s).mp hs)
    exact ⟨u, (hN s u).mpr hu⟩
  have hprivate (s : V) (hs : s ∈ L) (u : V) (hu : N s = {u}) (t : V)
      (ht : t ∈ L) (hut : u ∈ N t) : s = t := by
    by_contra hst
    have hsu : T.Adj s u := ((hN s u).mp (by simp [hu])).1
    apply hno (extension_by_exchange hT hTH hdeg hbound ((hS s).mp ((hL s).mp hs).1)
      ((hS t).mp ((hL t).mp ht).1) ((hN t u).mp hut).1.symm hst
      (Or.inr ⟨hsu, ((hL s).mp hs).2, ?_⟩))
    intro v hsv hv
    apply lt_of_le_of_ne (hbound hsv)
    intro heq
    have h : v ∈ N s := (hN s v).mpr ⟨hsv, heq⟩
    exact hv (by simpa [hu] using h)
  obtain ⟨f, hf, hm⟩ := private_neighbors_hall hT.isAcyclic L N
    (fun s hs => hpos s ((hL s).mp hs).1)
    (fun s hs u hu => ⟨((hN s u).mp hu).1,
      fun huL => hind ((hL s).mp hs).1 ((hL u).mp huL).1 ((hN s u).mp hu).1⟩) hprivate
  let Y := (Finset.univ : Finset (↑L : Type _)).image f
  have hY (y : V) : y ∈ Y ↔ ∃ s : (↑L : Type _), f s = y := by simp [Y]
  have hYcard : #Y = #L := by simp [Y, Finset.card_image_of_injective _ hf]
  have hdis : Disjoint S Y := by
    apply Finset.disjoint_left.mpr
    intro y hyS hyY
    obtain ⟨s, rfl⟩ := (hY y).mp hyY
    exact hind ((hL s).mp s.property).1 hyS ((hN s (f s)).mp (hm s)).1
  have hYdeg (y : V) (hy : y ∈ Y) : 3 ≤ T.degree y := by
    obtain ⟨s, rfl⟩ := (hY y).mp hy
    have he := ((hN s (f s)).mp (hm s)).2
    have hl := ((hL s).mp s.property).2
    omega
  have hsumLY : (∑ s ∈ L, T.degree s) + (∑ y ∈ Y, T.degree y) = (k + 2) * #L := by
    dsimp only [Y]
    rw [show (∑ s ∈ L, T.degree s) = ∑ s : (↑L : Type _), T.degree s from
      (Finset.sum_coe_sort L _).symm, Finset.sum_image (fun _ _ _ _ h => hf h),
      ← Finset.sum_add_distrib, mul_comm]
    simpa using Finset.sum_const_nat (s := (Finset.univ : Finset (↑L : Type _)))
      (fun s _ => ((hN s (f s)).mp (hm s)).2)
  have hsub : L ⊆ S := Finset.filter_subset _ _
  have hsumS : ∑ s ∈ S, T.degree s = k * #(S \ L) + ∑ s ∈ L, T.degree s := by
    conv_lhs => rw [← Finset.sdiff_union_of_subset hsub, Finset.sum_union Finset.sdiff_disjoint]
    congr 1
    rw [mul_comm]
    exact Finset.sum_const_nat fun s hs => by
      have hsS := (Finset.mem_sdiff.mp hs).1
      have hsL := (Finset.mem_sdiff.mp hs).2
      have hd := hdeg s
      simp only [hL s, hsS, true_and, not_lt] at hsL
      omega
  have hsum : ∑ v ∈ S ∪ Y, T.degree v = k * #S + 2 * #L := by
    rw [Finset.sum_union hdis, hsumS, Nat.add_assoc, hsumLY, Nat.add_mul,
      ← Nat.add_assoc, ← Nat.mul_add, Finset.card_sdiff_add_card_eq_card hsub]
  have hinside : {e ∈ T.edgeFinset | e.toFinset ⊆ S ∪ Y} ⊆
      {e ∈ T.edgeFinset | e.toFinset ⊆ L ∪ Y} := by
    rintro ⟨a, b⟩ he
    obtain ⟨he, hab⟩ := Finset.mem_filter.mp he
    have hab' : T.Adj a b := mem_edgeFinset.mp he
    have inside (x y : V) (hxy : T.Adj x y) (hx : x ∈ S ∪ Y) (hy : y ∈ S ∪ Y) :
        x ∈ L ∪ Y := by
      rcases Finset.mem_union.mp hx with hxS | hxY
      · rcases Finset.mem_union.mp hy with hyS | hyY
        · exact (hind hxS hyS hxy).elim
        · apply Finset.mem_union_left
          refine (hL x).mpr ⟨hxS, ?_⟩
          have := hbound hxy
          have := hYdeg y hyY
          omega
      · exact Finset.mem_union_right _ hxY
    rw [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hab
    refine Finset.mem_filter.mpr ⟨he, ?_⟩
    rw [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨inside a b hab' hab.1 hab.2, inside b a hab'.symm hab.2 hab.1⟩
  have hcount := sum_degrees_le_edges_add_inside T (S ∪ Y)
  rw [hsum] at hcount
  have hforest := card_edges_inside_le hT.isAcyclic (L ∪ Y)
  have hcard := Finset.card_union_le L Y
  have hmono := Finset.card_le_card hinside
  have hTree := hT.card_edgeFinset
  change k * #S ≤ _
  omega

/-- The vertices of tree degree one. -/
noncomputable abbrev leaves [Fintype V] (T : SimpleGraph V) : Finset V :=
  Finset.univ.filter fun v => T.degree v = 1

/-- Rerouting one leaf of a saturated star through another leaf yields an admissible
tree on the same vertices with fewer leaves. -/
theorem star_move_leaf [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    (hcard : Fintype.card V = k + 2) {c a b : V}
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    let T := starGraph c
    let R := T.deleteEdges {s(c, a)} ⊔ edge b a
    R.IsTree ∧ AdjacentDegreeBound k R ∧ #(leaves R) < #(leaves T) := by
  intro T R
  let D := T.deleteEdges {s(c, a)}
  have he : T.Adj c a := starGraph_center_adj hca
  have hb : D.Adj c b := deleteEdges_adj.mpr
    ⟨starGraph_center_adj hcb, by simp [hca, hab.symm]⟩
  have hn : ¬D.Adj b a := by
    intro h
    exact ((starGraph_adj.mp (deleteEdges_adj.mp h).1).2).elim hcb.symm hca.symm
  have hdC : T.degree c = k + 1 := by
    have h : T.degree c = Fintype.card V - 1 := by
      simpa only [← ncard_neighborSet, T] using degree_starGraph_center (r := c)
    omega
  have hdL {v : V} (hv : v ≠ c) : T.degree v = 1 := by
    simpa only [← ncard_neighborSet] using degree_starGraph_of_ne_center hv
  have hdiff (v : V) :
      R.degree v + (if v = c ∨ v = a then 1 else 0) =
        T.degree v + (if v = b ∨ v = a then 1 else 0) := by
    have h1 := degree_delete_edge T he v
    have h2 := degree_sup_edge D hab.symm hn v
    change D.degree v + _ = _ at h1
    change R.degree v = D.degree v + _ at h2
    omega
  have hcdeg : R.degree c = k := by
    have h := hdiff c
    simp [hca, hcb, hdC] at h
    omega
  have hbdeg : R.degree b = 2 := by
    have h := hdiff b
    simp [hcb.symm, hab.symm, hdL hcb.symm] at h
    omega
  have hrest (v : V) (hv : v ≠ c) (hvb : v ≠ b) : R.degree v = 1 := by
    have h := hdiff v
    simp [hv, hvb, hdL hv] at h
    exact h
  have hcenter {v : V} (hv : v ≠ c) : R.degree c + R.degree v ≤ k + 2 := by
    rw [hcdeg]
    by_cases h : v = b
    · rw [h, hbdeg]
    · rw [hrest v hv h]
      omega
  refine ⟨isTree_replace_edge (isTree_starGraph c) he hb.reachable, ?_, ?_⟩
  · intro i j hij
    rcases hij with hij | hij
    · obtain ⟨hne, hi | hj⟩ := starGraph_adj.mp (deleteEdges_adj.mp hij).1
      · subst i
        exact hcenter hne.symm
      · subst j
        simpa only [Nat.add_comm] using hcenter hne
    · rcases (edge_adj ..).mp hij |>.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hbdeg, hrest _ hca.symm hab]
        omega
      · rw [hbdeg, hrest _ hca.symm hab]
        omega
  · apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro v hv
      have h := (Finset.mem_filter.mp hv).2
      have hvc : v ≠ c := fun heq => by rw [heq, hcdeg] at h; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdL hvc⟩
    · intro eq
      have h : b ∈ leaves T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdL hcb.symm⟩
      rw [← eq] at h
      have heq := (Finset.mem_filter.mp h).2
      omega

end D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension
