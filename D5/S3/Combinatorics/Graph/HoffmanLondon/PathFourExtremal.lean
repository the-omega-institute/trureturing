/- GID: D5/S3/Combinatorics/Graph/HoffmanLondon/PathFourExtremal
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HoffmanLondon/PathFourExtremal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: Minimizes the four-vertex path homomorphism count among trees of fixed order. -/

module

public import D5.S3.Combinatorics.Graph.HoffmanLondon.PathFour
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HoffmanLondon

open SimpleGraph

universe u

private abbrev IndependentSets {V : Type u} (G : SimpleGraph V) :=
  {s : Set V // G.IsIndepSet s}

private noncomputable def independentCount {V : Type u} (G : SimpleGraph V) : ℕ :=
  Nat.card (IndependentSets G)

private def restrictIndependent {V : Type u} (G : SimpleGraph V) (A : Set V) :
    {s : IndependentSets G // s.val ⊆ A} ≃ IndependentSets (G.induce A) where
  toFun s := ⟨Subtype.val ⁻¹' s.val.val, fun _ hx _ hy hxy =>
    s.val.property hx hy (fun h => hxy (Subtype.ext h))⟩
  invFun s := ⟨⟨Subtype.val '' s.val, by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact s.property hx hy (fun h => hxy (congrArg Subtype.val h))⟩, by
    rintro _ ⟨x, _, rfl⟩
    exact x.property⟩
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    ext x
    exact ⟨fun ⟨y, hy, he⟩ => he ▸ hy, fun hx => ⟨⟨x, s.property hx⟩, hx, rfl⟩⟩
  right_inv s := by
    apply Subtype.ext
    exact Set.preimage_image_eq _ Subtype.val_injective

private abbrev deleteOne {V : Type u} (v : V) : Set V := {x | x ≠ v}

private abbrev deleteTwo {V : Type u} (v w : V) : Set V := {x | x ≠ v ∧ x ≠ w}

private abbrev outsideClosedNeighborhood {V : Type u} (G : SimpleGraph V) (v : V) :
    Set V := {x | x ≠ v ∧ ¬ G.Adj v x}

private def independentWithout {V : Type u} (G : SimpleGraph V) (v : V) :
    {s : IndependentSets G // v ∉ s.val} ≃ IndependentSets (G.induce (deleteOne v)) :=
  (Equiv.subtypeEquivRight fun s => by
    change v ∉ s.val ↔ ∀ ⦃x⦄, x ∈ s.val → x ≠ v
    exact ⟨fun h x hx he => h (he ▸ hx), fun h hv => h hv rfl⟩).trans
    (restrictIndependent G (deleteOne v))

private def independentWith {V : Type u} (G : SimpleGraph V) (v : V) :
    {s : IndependentSets G // v ∈ s.val} ≃
      IndependentSets (G.induce (outsideClosedNeighborhood G v)) :=
  (show {s : IndependentSets G // v ∈ s.val} ≃
      {s : IndependentSets G // s.val ⊆ outsideClosedNeighborhood G v} from
    { toFun := fun s => ⟨⟨s.val.val \ {v}, fun _ hx _ hy hxy =>
          s.val.property hx.1 hy.1 hxy⟩,
        fun _ hx => ⟨hx.2, s.val.property s.property hx.1 (Ne.symm hx.2)⟩⟩
      invFun := fun s => ⟨⟨insert v s.val.val, by
        intro x hx y hy hxy
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · rcases Set.mem_insert_iff.mp hy with rfl | hy
          · exact (hxy rfl).elim
          · exact (s.property hy).2
        · rcases Set.mem_insert_iff.mp hy with rfl | hy
          · exact fun ha => (s.property hx).2 ha.symm
          · exact s.val.property hx hy hxy⟩, Set.mem_insert _ _⟩
      left_inv := fun s => by
        apply Subtype.ext
        apply Subtype.ext
        change insert v (s.val.val \ {v}) = s.val.val
        rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem s.property]
      right_inv := fun s => by
        apply Subtype.ext
        apply Subtype.ext
        ext x
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        have hv : v ∉ s.val.val := fun hv => (s.property hv).1 rfl
        by_cases h : x = v <;> simp_all
    }).trans (restrictIndependent G (outsideClosedNeighborhood G v))

private theorem independentCount_recurrence {V : Type u} [Finite V]
    (G : SimpleGraph V) (v : V) :
    independentCount G = independentCount (G.induce (deleteOne v)) +
      independentCount (G.induce (outsideClosedNeighborhood G v)) := by
  classical
  let e := (Equiv.sumCompl (fun s : IndependentSets G => v ∈ s.val)).symm.trans
    (Equiv.sumCongr (independentWith G v) (independentWithout G v))
  rw [independentCount, Nat.card_congr e, Nat.card_sum]
  exact Nat.add_comm _ _

private theorem independentCount_isolate {V : Type u} [Finite V] {G : SimpleGraph V}
    {v : V} (hv : ∀ x, ¬G.Adj v x) :
    independentCount G = 2 * independentCount (G.induce (deleteOne v)) := by
  have h : outsideClosedNeighborhood G v = deleteOne v := by ext x; simp [hv]
  rw [independentCount_recurrence G v, h, two_mul]

private theorem independentCount_leaf {V : Type u} [Finite V] {G : SimpleGraph V}
    {v w : V} (hw : G.Adj v w) (hv : ∀ x, G.Adj v x → x = w) :
    independentCount G = independentCount (G.induce (deleteOne v)) +
      independentCount (G.induce (deleteTwo v w)) := by
  have h : outsideClosedNeighborhood G v = deleteTwo v w := by
    ext x
    have hx : G.Adj v x ↔ x = w := ⟨hv x, fun he => he.symm ▸ hw⟩
    change (x ≠ v ∧ ¬G.Adj v x) ↔ (x ≠ v ∧ x ≠ w)
    rw [hx]
  rw [independentCount_recurrence G v, h]

private theorem card_deleteOne {V : Type u} [Finite V] (v : V) :
    Nat.card (deleteOne v) + 1 = Nat.card V := by
  change ({v} : Set V)ᶜ.ncard + 1 = Nat.card V
  simpa only [Set.ncard_singleton] using Set.ncard_compl_add_ncard ({v} : Set V)

private theorem card_deleteTwo {V : Type u} [Finite V] {v w : V} (h : v ≠ w) :
    Nat.card (deleteTwo v w) + 2 = Nat.card V := by
  have he : deleteTwo v w = ({v, w} : Set V)ᶜ := by
    ext x
    change (x ≠ v ∧ x ≠ w) ↔ x ∉ ({v, w} : Set V)
    simp
  rw [he, Nat.card_coe_set_eq]
  simpa only [Set.ncard_pair h] using Set.ncard_compl_add_ncard ({v, w} : Set V)

private theorem independentCount_small {V : Type u} [Finite V] {G : SimpleGraph V}
    (h : Nat.card V ≤ 1) : independentCount G = Nat.fib (Nat.card V + 2) := by
  classical
  have : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp h
  let e : IndependentSets G ≃ Set V :=
    Equiv.subtypeUnivEquiv fun _ _ _ _ _ hxy => (hxy (Subsingleton.elim _ _)).elim
  let := Fintype.ofFinite V
  have hc : independentCount G = 2 ^ Nat.card V := by
    rw [independentCount, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_set,
      Nat.card_eq_fintype_card]
  rcases (show Nat.card V = 0 ∨ Nat.card V = 1 by omega) with he | he <;>
    rw [hc, he] <;> decide

private theorem exists_isolate_or_leaf {V : Type u} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (h : G.IsAcyclic) :
    (∃ v, ∀ x, ¬G.Adj v x) ∨ (∃ v w, G.Adj v w ∧ ∀ x, G.Adj v x → x = w) := by
  classical
  by_cases hi : ∃ v, ∀ x, ¬G.Adj v x
  · exact Or.inl hi
  push Not at hi
  let v : V := Classical.choice inferInstance
  obtain ⟨w, hw⟩ := hi v
  let C := G.connectedComponentMk v
  have hvC : v ∈ C.supp := rfl
  let vC : C := ⟨v, hvC⟩
  let wC : C := ⟨w, C.mem_supp_of_adj_mem_supp hvC hw⟩
  have : Nontrivial C := ⟨⟨vC, wC, fun he => hw.ne (congrArg Subtype.val he)⟩⟩
  let := Fintype.ofFinite C
  have ht : C.toSimpleGraph.IsTree := ⟨C.connected_toSimpleGraph, h.induce _⟩
  obtain ⟨a, ha⟩ := ht.exists_vert_degree_one_of_nontrivial
  obtain ⟨b, hab, hb⟩ := degree_eq_one_iff_existsUnique_adj.mp ha
  exact Or.inr ⟨a.val, b.val, hab, fun x hx =>
    congrArg Subtype.val (hb ⟨x, C.mem_supp_of_adj_mem_supp a.property hx⟩ hx)⟩

private abbrev HasAtMostTwoNeighbors {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ ⦃v a b c⦄, G.Adj v a → G.Adj v b → G.Adj v c → a = b ∨ a = c ∨ b = c

private theorem neighbors_eq_of_preconnected_delete {V : Type u} {G : SimpleGraph V}
    (ha : G.IsAcyclic) {v w a b : V} (h : (G.induce (deleteTwo v w)).Preconnected)
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hav : a ≠ v) (hbv : b ≠ v) : a = b := by
  by_contra hab
  let D := G.deleteEdges {s(w, a)}
  let f : G.induce (deleteTwo v w) →g D :=
    ⟨Subtype.val, fun {x y} hxy => by
      refine deleteEdges_adj.mpr ⟨hxy, ?_⟩
      simp [x.property.2, y.property.2]⟩
  have hwb' : D.Adj w b := deleteEdges_adj.mpr ⟨hwb, by
    simp [Ne.symm hab, hwa.ne]⟩
  have hba : D.Reachable b a :=
    (h ⟨b, hbv, hwb.ne.symm⟩ ⟨a, hav, hwa.ne.symm⟩).map f
  exact (isAcyclic_iff_forall_adj_isBridge.mp ha hwa) (hwb'.reachable.trans hba)

private theorem preconnected_of_delete_leaf {V : Type u} {G : SimpleGraph V}
    {v w : V} (hvw : G.Adj v w) (h : (G.induce (deleteOne v)).Preconnected) :
    G.Preconnected := by
  have hr (x : V) : G.Reachable w x := by
    by_cases hx : x = v
    · subst x
      exact hvw.symm.reachable
    · exact (h ⟨w, hvw.ne.symm⟩ ⟨x, hx⟩).map (Embedding.induce _).toHom
  exact fun a b => (hr a).symm.trans (hr b)

private theorem atMostTwoNeighbors_of_delete_leaf {V : Type u} {G : SimpleGraph V}
    (ha : G.IsAcyclic) {v w : V} (hvw : G.Adj v w)
    (hv : ∀ x, G.Adj v x → x = w)
    (h₁ : HasAtMostTwoNeighbors (G.induce (deleteOne v)))
    (h₂ : (G.induce (deleteTwo v w)).Preconnected) : HasAtMostTwoNeighbors G := by
  intro z a b c hza hzb hzc
  by_cases hz : z = v
  · subst z
    exact Or.inl ((hv a hza).trans (hv b hzb).symm)
  by_cases hzw : z = w
  · subst z
    have he {x y : V} (hx : G.Adj w x) (hy : G.Adj w y) (hxv : x ≠ v) (hyv : y ≠ v) :=
      neighbors_eq_of_preconnected_delete ha h₂ hx hy hxv hyv
    by_contra h
    push Not at h
    obtain ⟨hab, hac, hbc⟩ := h
    by_cases hav : a = v
    · exact hbc (he hzb hzc (fun hbv => hab (hav.trans hbv.symm))
        (fun hcv => hac (hav.trans hcv.symm)))
    by_cases hbv : b = v
    · exact hac (he hza hzc hav (fun hcv => hbc (hbv.trans hcv.symm)))
    exact hab (he hza hzb hav hbv)
  · have hne {x : V} (hx : G.Adj z x) : x ≠ v := by
      rintro rfl
      exact hzw (hv z hx.symm)
    have hor := h₁ (v := ⟨z, hz⟩) (a := ⟨a, hne hza⟩) (b := ⟨b, hne hzb⟩)
      (c := ⟨c, hne hzc⟩) hza hzb hzc
    exact hor.imp (congrArg Subtype.val) (Or.imp (congrArg Subtype.val) (congrArg Subtype.val))

private theorem forest_independentCount {V : Type u} [Finite V] {G : SimpleGraph V}
    (ha : G.IsAcyclic) :
    Nat.fib (Nat.card V + 2) ≤ independentCount G ∧
      (independentCount G = Nat.fib (Nat.card V + 2) →
        G.Preconnected ∧ HasAtMostTwoNeighbors G) := by
  generalize hn : Nat.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases hn₁ : n ≤ 1
    · have hs : Nat.card V ≤ 1 := hn ▸ hn₁
      have : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp hs
      refine ⟨?_, fun _ =>
        ⟨fun a b => (Subsingleton.elim a b) ▸ Reachable.rfl,
          fun {_ a b _} _ _ _ => Or.inl (Subsingleton.elim a b)⟩⟩
      rw [← hn, independentCount_small hs]
    have : Nonempty V := (Nat.card_ne_zero.mp (by omega)).1
    rcases exists_isolate_or_leaf ha with ⟨v, hv⟩ | ⟨v, w, hvw, hv⟩
    · have h₁ := card_deleteOne v
      obtain ⟨hl, _⟩ := ih _ (by omega) (ha.induce (deleteOne v)) rfl
      have hlt : Nat.fib (n + 2) < independentCount G := by
        rw [independentCount_isolate hv, Nat.fib_add_two]
        have hidx : Nat.card (deleteOne v) + 2 = n + 1 := by omega
        rw [hidx] at hl
        have hf := Nat.fib_lt_fib_succ (n := n) (by omega)
        omega
      exact ⟨hlt.le, fun he => (Nat.ne_of_lt hlt he.symm).elim⟩
    · have h₁ := card_deleteOne v
      have h₂ := card_deleteTwo hvw.ne
      obtain ⟨hl₁, he₁⟩ := ih _ (by omega) (ha.induce (deleteOne v)) rfl
      obtain ⟨hl₂, he₂⟩ := ih _ (by omega) (ha.induce (deleteTwo v w)) rfl
      have idx₁ : Nat.card (deleteOne v) + 2 = n + 1 := by omega
      have idx₂ : Nat.card (deleteTwo v w) + 2 = n := by omega
      rw [idx₁] at hl₁ he₁
      rw [idx₂] at hl₂ he₂
      have hc := independentCount_leaf hvw hv
      rw [Nat.fib_add_two]
      refine ⟨by omega, fun he => ?_⟩
      obtain ⟨hp₁, hd₁⟩ := he₁ (by omega)
      obtain ⟨hp₂, _⟩ := he₂ (by omega)
      exact ⟨preconnected_of_delete_leaf hvw hp₁,
        atMostTwoNeighbors_of_delete_leaf ha hvw hv hd₁ hp₂⟩

private theorem isSpanning_of_longest_path {V : Type u} {G : SimpleGraph V}
    (hc : G.Connected) (hd : HasAtMostTwoNeighbors G) {a b : V} {p : G.Walk a b}
    (hp : p.IsPath) (hmax : ∀ ⦃x y : V⦄ (q : G.Walk x y), q.IsPath → q.length ≤ p.length) :
    p.toSubgraph.IsSpanning := by
  intro x
  rw [p.mem_verts_toSubgraph]
  by_contra hx
  obtain ⟨q⟩ := hc a x
  let S : Set V := {v | v ∈ p.support}
  obtain ⟨d, _, hd₁, hd₂⟩ := q.exists_boundary_dart S p.start_mem_support hx
  obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hd₁
  have hdi : G.Adj (p.getVert i) d.snd := hi.symm ▸ d.adj
  by_cases hz : i = 0
  · subst i
    rw [p.getVert_zero] at hdi
    have h := hmax (p.cons hdi.symm) (hp.cons hd₂)
    simp at h
  by_cases hl : i = p.length
  · subst i
    rw [p.getVert_length] at hdi
    have h := hmax (p.concat hdi) (hp.concat hd₂ hdi)
    simp at h
  have hprev := p.adj_getVert_succ (i := i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega] at hprev
  have hnext := p.adj_getVert_succ (i := i) (by omega)
  rcases hd hprev.symm hnext hdi with h | h | h
  · have := hp.getVert_injOn (show i - 1 ≤ p.length by omega)
      (show i + 1 ≤ p.length by omega) h
    omega
  · exact hd₂ (h ▸ p.getVert_mem_support (i - 1))
  · exact hd₂ (h ▸ p.getVert_mem_support (i + 1))

private theorem pathGraph_iso_of_atMostTwoNeighbors {V : Type u} [Finite V]
    {G : SimpleGraph V} (ht : G.IsTree) (hd : HasAtMostTwoNeighbors G) :
    Nonempty (G ≃g pathGraph (Nat.card V)) := by
  classical
  have := ht.connected.nonempty
  obtain ⟨a, b, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  let e := p.toSubgraph.spanningCoeEquivCoeOfSpanning
    (isSpanning_of_longest_path ht.connected hd hp (fun {_ _} => hmax _ _))
  have hle := p.toSubgraph.spanningCoe_le
  have ht' : p.toSubgraph.spanningCoe.IsTree :=
    ⟨e.connected_iff.mpr p.toSubgraph_connected, ht.isAcyclic.anti hle⟩
  have hm := (ht.connected.maximal_le_isAcyclic_iff_isTree hle).mpr ht'
  have he : p.toSubgraph.spanningCoe = G :=
    le_antisymm hle (hm.le_of_ge ⟨le_rfl, ht.isAcyclic⟩ hle)
  let f : pathGraph (p.length + 1) ≃g G :=
    cast (congrArg (fun H : SimpleGraph V => pathGraph (p.length + 1) ≃g H) he)
      (hp.pathGraphIsoToSubgraph.trans e.symm)
  have hcard : p.length + 1 = Nat.card V := by
    simpa only [Nat.card_fin] using Nat.card_congr f.toEquiv
  exact hcard ▸ ⟨f.symm⟩

private theorem independentCount_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : independentCount G = independentCount H := by
  apply Nat.card_congr
  refine e.toEquiv.setCongr.subtypeEquiv fun s => ?_
  change G.IsIndepSet s ↔ H.IsIndepSet (e '' s)
  constructor
  · intro h
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy hAdj
    exact h hx hy (fun he => hxy (congrArg e he)) (e.map_adj_iff.mp hAdj)
  · intro h x hx y hy hxy hAdj
    exact h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (fun he => hxy (e.injective he))
      (e.map_adj_iff.mpr hAdj)

private def pathGraphSuffixIso (n k : ℕ) :
    pathGraph n ≃g (pathGraph (n + k)).induce {x | k ≤ x.val} where
  toFun x := ⟨⟨x.val + k, by have := x.isLt; omega⟩, Nat.le_add_left _ _⟩
  invFun x := ⟨x.val.val - k, by
    have hx := x.val.isLt
    have hk : k ≤ x.val.val := x.property
    omega⟩
  left_inv x := Fin.ext (by dsimp; omega)
  right_inv x := Subtype.ext (Fin.ext (by
    have hk : k ≤ x.val.val := x.property
    dsimp
    omega))
  map_rel_iff' := by
    intro x y
    change (pathGraph (n + k)).Adj _ _ ↔ (pathGraph n).Adj x y
    rw [pathGraph_adj, pathGraph_adj]
    dsimp
    omega

private theorem independentCount_pathGraph : ∀ n, independentCount (pathGraph n) = Nat.fib (n + 2)
  | 0 => by simpa only [Nat.card_fin] using independentCount_small (G := pathGraph 0) (by simp)
  | 1 => by simpa only [Nat.card_fin] using independentCount_small (G := pathGraph 1) (by simp)
  | n + 2 => by
    let v : Fin (n + 2) := ⟨0, by omega⟩
    let w : Fin (n + 2) := ⟨1, by omega⟩
    have hvw : (pathGraph (n + 2)).Adj v w := pathGraph_adj.mpr (Or.inl rfl)
    have hv (x : Fin (n + 2)) (h : (pathGraph (n + 2)).Adj v x) : x = w := by
      apply Fin.ext
      have h' := pathGraph_adj.mp h
      change 0 + 1 = x.val ∨ x.val + 1 = 0 at h'
      change x.val = 1
      omega
    have h₁ : deleteOne v = {x | 1 ≤ x.val} := by
      ext x
      change x ≠ v ↔ 1 ≤ x.val
      rw [Fin.ne_iff_vne]
      change x.val ≠ 0 ↔ 1 ≤ x.val
      omega
    have h₂ : deleteTwo v w = {x | 2 ≤ x.val} := by
      ext x
      change (x ≠ v ∧ x ≠ w) ↔ 2 ≤ x.val
      rw [Fin.ne_iff_vne, Fin.ne_iff_vne]
      change (x.val ≠ 0 ∧ x.val ≠ 1) ↔ 2 ≤ x.val
      omega
    rw [independentCount_leaf hvw hv, h₁, h₂,
      ← independentCount_iso (pathGraphSuffixIso (n + 1) 1),
      ← independentCount_iso (pathGraphSuffixIso n 2),
      independentCount_pathGraph (n + 1), independentCount_pathGraph n]
    rw [Nat.fib_add_two (n := n + 2), Nat.add_comm]

/-- Among finite trees of a fixed order, the path has strictly fewer homomorphisms
to the four-vertex path than any tree nonisomorphic to it. -/
theorem homCount_pathFour_lt_of_not_iso_pathGraph {V : Type u} [Finite V]
    (G : SimpleGraph V) (ht : G.IsTree) (hn : ¬ Nonempty (G ≃g pathGraph (Nat.card V))) :
    homCount (pathGraph (Nat.card V)) (pathGraph 4) < homCount G (pathGraph 4) := by
  have hp : (pathGraph (Nat.card V)).IsTree :=
    isTree_pathGraph.mpr (Nat.card_ne_zero.mpr ⟨ht.connected.nonempty, inferInstance⟩)
  rw [homCount_pathFour _ hp.connected hp.isBipartite, homCount_pathFour _ ht.connected ht.isBipartite]
  change 2 * independentCount (pathGraph (Nat.card V)) < 2 * independentCount G
  rw [independentCount_pathGraph]
  obtain ⟨hle, he⟩ := forest_independentCount ht.isAcyclic
  have hlt : Nat.fib (Nat.card V + 2) < independentCount G :=
    lt_of_le_of_ne hle fun h => hn (pathGraph_iso_of_atMostTwoNeighbors ht (he h.symm).2)
  omega

end D5.S3.Combinatorics.Graph.HoffmanLondon
