/- GID: D5/S3/Combinatorics/Graph/Cactus/NativeIncidence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Cactus/NativeIncidence
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected]
   utility: none
   digest: The incidence graph of the original vertices and edge blocks is a tree. -/

import D5.S3.Combinatorics.Graph.Cactus.CycleEdgeFamilies
import D5.S3.Combinatorics.Graph.Cactus.MarkedAttachments
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Finite.Sum

/-! # Native cactus incidence tree

The incidence graph of the original vertices and edge blocks is a tree.
This contributes to the maximum direction of §5.3(3) in
https://arxiv.org/pdf/2612.02504v1#page=17.

admission_basis: escape-witness.
-/

set_option autoImplicit false

open SimpleGraph
open scoped Sym2 BigOperators
open D5.S3.Combinatorics.Graph.Cactus.CycleEdgeFamilies

namespace D5.S3.Combinatorics.Graph.Cactus.NativeIncidence

variable {V : Type*} {G T : SimpleGraph V}

/-- Ambient bridge edges. -/
def bridges (G : SimpleGraph V) : Set (Sym2 V) := {e | e ∈ G.edgeSet ∧ G.IsBridge e}

/-- Block indices come from the original simple-cycle edge sets and the bridges. -/
abbrev Block (G : SimpleGraph V) := (cycles G) ⊕ (bridges G)

def blockEdges (G : SimpleGraph V) : Block G → Set (Sym2 V)
  | .inl C => C.val
  | .inr e => {e.val}

def blockVerts (G : SimpleGraph V) (B : Block G) : Set V :=
  {v | ∃ e ∈ blockEdges G B, v ∈ e}

/-- Native vertex–block incidence graph, including non-cut vertices. -/
def incidence (G : SimpleGraph V) : SimpleGraph (V ⊕ Block G) where
  Adj x y := match x, y with
    | .inl v, .inr B | .inr B, .inl v => v ∈ blockVerts G B
    | _, _ => False
  symm := ⟨by intro x y h; cases x <;> cases y <;> exact h⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

private theorem cycle_subset {C : Set (Sym2 V)} (hC : C ∈ cycles G) : C ⊆ G.edgeSet := by
  obtain ⟨v, p, hp, rfl⟩ := hC
  exact p.edges_subset_edgeSet

theorem blockEdges_subset (B : Block G) : blockEdges G B ⊆ G.edgeSet := by
  cases B with
  | inl C => exact cycle_subset C.property
  | inr e => exact Set.singleton_subset_iff.mpr e.property.1

private theorem bridge_iff {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.IsBridge e ↔ ∀ C ∈ cycles G, e ∉ C := by
  rw [isBridge_iff_forall_cycle_notMem he]
  constructor
  · rintro h C ⟨v, p, hp, rfl⟩
    exact h p hp
  · intro h v p hp
    exact h p.edgeSet ⟨v, p, hp, rfl⟩

private theorem same_cycle (hG : EdgeCactus G) {C D : Set (Sym2 V)}
    (hC : C ∈ cycles G) (hD : D ∈ cycles G) {e : Sym2 V} (heC : e ∈ C) (heD : e ∈ D) :
    C = D := by
  by_contra hne
  exact Set.disjoint_left.mp (hG hC hD hne) heC heD

/-- The native blocks partition the ambient edges. -/
theorem existsUnique_block (hG : EdgeCactus G) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃! B : Block G, e ∈ blockEdges G B := by
  classical
  by_cases h : ∃ C ∈ cycles G, e ∈ C
  · obtain ⟨C, hC, heC⟩ := h
    refine ⟨.inl ⟨C, hC⟩, heC, ?_⟩
    rintro (D | d) hd
    · exact congrArg Sum.inl (Subtype.ext (same_cycle hG D.property hC hd heC))
    · have he' : e = d.val := Set.mem_singleton_iff.mp hd
      exact ((bridge_iff he).mp (he' ▸ d.property.2) C hC heC).elim
  · have hb : G.IsBridge e := (bridge_iff he).mpr fun C hC heC => h ⟨C, hC, heC⟩
    refine ⟨.inr ⟨e, he, hb⟩, rfl, ?_⟩
    rintro (C | d) hd
    · exact (h ⟨C.val, C.property, hd⟩).elim
    · exact congrArg Sum.inr (Subtype.ext (Set.mem_singleton_iff.mp hd).symm)

private theorem fundamental_cycle (hTG : T ≤ G) (hT : T.Connected) {e : Sym2 V}
    (he : e ∈ G.edgeSet \ T.edgeSet) :
    ∃ C ∈ cycles G, e ∈ C ∧ C \ T.edgeSet = {e} := by
  classical
  induction e with
  | h u v =>
    have huv : G.Adj u v := he.1
    obtain ⟨p, hp⟩ := (hT v u).exists_isPath
    let q := p.mapLe hTG
    have hq : q.IsPath := hp.mapLe hTG
    have hTree : ∀ d ∈ q.edges, d ∈ T.edgeSet := by
      intro d hd
      exact p.edges_subset_edgeSet (by simpa [q] using hd)
    have hCycle : (q.cons huv).IsCycle :=
      (q.cons_isCycle_iff huv).mpr ⟨hq, fun hd => he.2 (hTree _ hd)⟩
    refine ⟨(q.cons huv).edgeSet, ⟨u, q.cons huv, hCycle, rfl⟩, by simp, ?_⟩
    ext d
    change (d ∈ (q.cons huv).edges ∧ d ∉ T.edgeSet) ↔ d = s(u,v)
    rw [Walk.edges_cons, List.mem_cons]
    exact ⟨fun ⟨h, hn⟩ => h.resolve_right (fun hd => hn (hTree d hd)),
      fun hd => ⟨Or.inl hd, hd.symm ▸ he.2⟩⟩

private theorem cycle_has_outside (hT : T.IsAcyclic) {C : Set (Sym2 V)}
    (hC : C ∈ cycles G) : ∃ e ∈ C, e ∉ T.edgeSet := by
  classical
  by_contra h
  obtain ⟨v, p, hp, rfl⟩ := hC
  have hsub : ∀ e ∈ p.edges, e ∈ T.edgeSet := fun e he => by
    by_contra hne
    exact h ⟨e, he, hne⟩
  exact hT (p.transfer T hsub) ((Walk.isCycle_transfer hsub).mpr hp)

/-- Every native cycle has exactly one edge outside any spanning tree. -/
theorem existsUnique_outside (hG : EdgeCactus G) (hTG : T ≤ G) (hT : T.IsTree)
    (C : cycles G) : ∃! e : Sym2 V, e ∈ C.val ∧ e ∉ T.edgeSet := by
  obtain ⟨e, he, heT⟩ := cycle_has_outside (G := G) hT.isAcyclic C.property
  obtain ⟨D, hD, heD, hdiff⟩ :=
    fundamental_cycle hTG hT.connected ⟨cycle_subset C.property he, heT⟩
  have hEq := same_cycle hG C.property hD he heD
  refine ⟨e, ⟨he, heT⟩, fun d hd => ?_⟩
  exact Set.mem_singleton_iff.mp (show d ∈ ({e} : Set (Sym2 V)) from hdiff ▸ hEq ▸ hd)

private noncomputable def outsideEquiv (hG : EdgeCactus G) (hTG : T ≤ G) (hT : T.IsTree) :
    (cycles G) ≃ (G.edgeSet \ T.edgeSet : Set (Sym2 V)) := by
  classical
  let ex (C : cycles G) := (existsUnique_outside hG hTG hT C).exists
  let f (C : cycles G) : (G.edgeSet \ T.edgeSet : Set (Sym2 V)) :=
    ⟨(ex C).choose, cycle_subset C.property (ex C).choose_spec.1, (ex C).choose_spec.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro C D h
    apply Subtype.ext
    have heq : (ex C).choose = (ex D).choose := congrArg Subtype.val h
    exact same_cycle hG C.property D.property (ex C).choose_spec.1
      (heq.symm ▸ (ex D).choose_spec.1)
  · intro e
    obtain ⟨C, hC, he, hdiff⟩ := fundamental_cycle hTG hT.connected e.property
    refine ⟨⟨C, hC⟩, Subtype.ext ?_⟩
    exact Set.mem_singleton_iff.mp (hdiff ▸ (ex ⟨C,hC⟩).choose_spec)

/-- The number of edges in a finite connected cactus is its order minus one plus its cycle count. -/
theorem edge_count [Finite V] (hG : EdgeCactus G) (hconn : G.Connected) :
    Nat.card G.edgeSet + 1 = Nat.card V + Nat.card (cycles G) := by
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  have hcardT := (isTree_iff_connected_and_card.mp hT).2
  have heq := Nat.card_congr (outsideEquiv hG hTG hT)
  have hdiff := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hTG)
  change Nat.card (G.edgeSet \ T.edgeSet : Set (Sym2 V)) + Nat.card T.edgeSet =
    Nat.card G.edgeSet at hdiff
  omega

private theorem blockVerts_nonempty (B : Block G) : (blockVerts G B).Nonempty := by
  cases B with
  | inl C =>
    obtain ⟨v, p, hp, hC⟩ := C.property
    refine ⟨v, ?_⟩
    change ∃ e ∈ C.val, v ∈ e
    rw [hC]
    exact (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mp p.start_mem_support
  | inr e =>
    suffices h : ∃ v : V, v ∈ e.val from h.imp fun v hv => ⟨e.val, rfl, hv⟩
    obtain ⟨u, v⟩ := e.val
    exact ⟨u, by simp⟩

/-- Connectedness lifts to the native incidence graph by replacing an edge by two incidences. -/
theorem incidence_connected (hG : EdgeCactus G) (hc : G.Connected) :
    (incidence G).Connected := by
  have hadj {u v : V} (h : G.Adj u v) :
      (incidence G).Reachable (.inl u) (.inl v) := by
    obtain ⟨B, he, _⟩ := existsUnique_block hG (show s(u,v) ∈ G.edgeSet from h)
    have hu : (incidence G).Adj (.inl u) (.inr B) := ⟨s(u,v), he, by simp⟩
    have hv : (incidence G).Adj (.inr B) (.inl v) := ⟨s(u,v), he, by simp⟩
    exact hu.reachable.trans hv.reachable
  have hreach {u v : V} (w : G.Walk u v) :
      (incidence G).Reachable (.inl u) (.inl v) := by
    induction w with
    | nil => exact .refl _
    | cons h _ ih => exact (hadj h).trans ih
  let root := hc.nonempty.some
  have hroot (x : V ⊕ Block G) : (incidence G).Reachable (.inl root) x := by
    cases x with
    | inl v => exact hreach (hc root v).some
    | inr B =>
      obtain ⟨v, hv⟩ := blockVerts_nonempty B
      have h : (incidence G).Adj (.inl v) (.inr B) := hv
      exact (hreach (hc root v).some).trans h.reachable
  let : Nonempty (V ⊕ Block G) := ⟨.inl root⟩
  exact ⟨fun x y => (hroot x).symm.trans (hroot y)⟩

private noncomputable def incidenceEdgesEquiv :
    (Σ B : Block G, blockVerts G B) ≃ (incidence G).edgeSet := by
  let f (x : Σ B : Block G, blockVerts G B) : (incidence G).edgeSet :=
    ⟨s(Sum.inl x.2.val, Sum.inr x.1), x.2.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨B, v⟩ ⟨C, w⟩ h
    have he : s(Sum.inl v.val, Sum.inr B) = s(Sum.inl w.val, Sum.inr C) :=
      congrArg Subtype.val h
    simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, or_false] at he
    obtain ⟨hv, rfl⟩ := he
    exact congrArg (Sigma.mk B) (Subtype.ext hv)
  · rintro ⟨e, he⟩
    induction e with
    | h x y =>
      cases x <;> cases y
      · exact False.elim he
      · exact ⟨⟨_, _, he⟩, rfl⟩
      · exact ⟨⟨_, _, he⟩, Subtype.ext (Sym2.eq_swap)⟩
      · exact False.elim he

private noncomputable def blockEdgesEquiv (hG : EdgeCactus G) :
    (Σ B : Block G, blockEdges G B) ≃ G.edgeSet := by
  let f (x : Σ B : Block G, blockEdges G B) : G.edgeSet :=
    ⟨x.2.val, blockEdges_subset x.1 x.2.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨B, e⟩ ⟨C, d⟩ h
    have he : e.val = d.val := congrArg Subtype.val h
    obtain ⟨A, _, hA⟩ := existsUnique_block hG (blockEdges_subset B e.property)
    have hBC : B = C := (hA B e.property).trans (hA C (he.symm ▸ d.property)).symm
    subst C
    exact congrArg (Sigma.mk B) (Subtype.ext he)
  · intro e
    obtain ⟨B, hB, _⟩ := existsUnique_block hG e.property
    exact ⟨⟨B, e.val, hB⟩, rfl⟩

theorem card_cycle_block (C : cycles G) :
    Nat.card (blockVerts G (.inl C)) = C.val.ncard := by
  classical
  obtain ⟨v, p, hp, hC⟩ := C.property
  have hs : blockVerts G (.inl C) = (p.support.tail.toFinset : Set V) := by
    ext u
    change (∃ e ∈ C.val, u ∈ e) ↔ u ∈ (p.support.tail.toFinset : Set V)
    rw [hC, Finset.mem_coe, List.mem_toFinset]
    change (∃ e ∈ p.edges, u ∈ e) ↔ u ∈ p.support.tail
    rw [← Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil]
    have hv : v ∈ p.tail.support := by
      rw [p.support_tail_of_not_nil hp.not_nil]
      exact p.end_mem_tail_support hp.not_nil
    rw [← p.cons_support_tail hp.not_nil, List.mem_cons, List.tail_cons]
    exact ⟨fun h => h.elim (fun h => h.symm ▸ hv) id, Or.inr⟩
  have he : C.val = (p.edges.toFinset : Set (Sym2 V)) := by
    rw [hC]
    ext e
    change e ∈ p.edges ↔ e ∈ (p.edges.toFinset : Set (Sym2 V))
    simp
  change (blockVerts G (.inl C)).ncard = C.val.ncard
  rw [hs, he, Set.ncard_coe_finset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hp.support_nodup, List.toFinset_card_of_nodup hp.isTrail.edges_nodup]
  simp

private theorem card_bridge_block (e : bridges G) :
    Nat.card (blockVerts G (.inr e)) = 2 := by
  classical
  have hv : blockVerts G (.inr e) = (e.val.toFinset : Set V) := by
    ext v
    simp [blockVerts, blockEdges]
  change (blockVerts G (.inr e)).ncard = 2
  rw [hv, Set.ncard_coe_finset]
  exact e.val.card_toFinset_of_not_isDiag (G.not_isDiag_of_mem_edgeSet e.property.1)

private theorem card_blockEdges (e : bridges G) : Nat.card (blockEdges G (.inr e)) = 1 :=
  Set.ncard_singleton _

private theorem incidence_edge_count [Finite V] (hG : EdgeCactus G) :
    Nat.card (incidence G).edgeSet = Nat.card G.edgeSet + Nat.card (bridges G) := by
  classical
  let := Fintype.ofFinite (cycles G)
  let := Fintype.ofFinite (bridges G)
  rw [← Nat.card_congr (incidenceEdgesEquiv (G := G)), ← Nat.card_congr (blockEdgesEquiv hG),
    Nat.card_sigma, Nat.card_sigma, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hC (C : cycles G) : Nat.card (blockVerts G (.inl C)) =
      Nat.card (blockEdges G (.inl C)) := card_cycle_block C
  simp only [hC, card_bridge_block, card_blockEdges, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one]
  rw [Nat.card_eq_fintype_card]
  omega

/-- The native incidence graph on all vertices, simple cycles and bridge blocks is a tree. -/
theorem incidence_isTree [Finite V] (hG : EdgeCactus G) (hc : G.Connected) :
    (incidence G).IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨incidence_connected hG hc, ?_⟩
  have h := edge_count hG hc
  rw [incidence_edge_count hG, Nat.card_sum, Nat.card_sum]
  omega

/-- The vertex order for a connected cactus whose simple cycles all have size `k`. -/
theorem vertex_count [Finite V] (hG : EdgeCactus G) (hc : G.Connected)
    (k : ℕ) (hkpos : 1 ≤ k) (hk : ∀ C ∈ cycles G, C.ncard = k) :
    Nat.card V = 1 + Nat.card (bridges G) + Nat.card (cycles G) * (k - 1) := by
  classical
  let := Fintype.ofFinite (cycles G)
  let := Fintype.ofFinite (bridges G)
  have he := Nat.card_congr (blockEdgesEquiv hG)
  rw [Nat.card_sigma, Fintype.sum_sum_type] at he
  have hs (C : cycles G) : Nat.card (blockEdges G (.inl C)) = k := hk C.val C.property
  simp only [hs, card_blockEdges, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at he
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at he
  have h := edge_count hG hc
  rw [Nat.mul_sub, mul_one]
  have hle := Nat.mul_le_mul_left (Nat.card (cycles G)) hkpos
  rw [mul_one] at hle
  omega

end D5.S3.Combinatorics.Graph.Cactus.NativeIncidence

open SimpleGraph
open scoped Sym2 BigOperators
open D5.S3.Combinatorics.Graph.Cactus.CycleEdgeFamilies
open D5.S3.Combinatorics.Graph.Cactus.NativeIncidence

namespace D5.S3.Combinatorics.Graph.Cactus.NativeBlocks

variable {V : Type*} {G : SimpleGraph V}

/-- Every ambient edge between vertices of a block belongs to that block. -/
theorem block_induced [Finite V] (hG : EdgeCactus G) (hc : G.Connected)
    (B : Block G) (u v : blockVerts G B) :
    (G.induce (blockVerts G B)).Adj u v ↔ s(u.val,v.val) ∈ blockEdges G B := by
  refine ⟨fun huv => ?_, fun he => blockEdges_subset B he⟩
  obtain ⟨C, heC, _⟩ := existsUnique_block hG (show s(u.val,v.val) ∈ G.edgeSet from huv)
  suffices C = B by simpa only [← this] using heC
  by_contra hne
  have huvne : u.val ≠ v.val := (show G.Adj u.val v.val from huv).ne
  let a : V ⊕ Block G := .inl u.val
  let b : V ⊕ Block G := .inr B
  let x : V ⊕ Block G := .inr C
  let y : V ⊕ Block G := .inl v.val
  let F := (incidence G).deleteEdges {s(a,b)}
  have hab : (incidence G).Adj a b := u.property
  have hbridge : (incidence G).IsBridge s(a,b) :=
    isAcyclic_iff_forall_isBridge.mp (incidence_isTree hG hc).isAcyclic hab
  have hax : F.Adj a x := deleteEdges_adj.mpr
    ⟨⟨s(u.val,v.val), heC, by simp⟩, by simp [a,b,x,hne]⟩
  have hxy : F.Adj x y := deleteEdges_adj.mpr
    ⟨⟨s(u.val,v.val), heC, by simp⟩, by simp [a,b,x,y,hne]⟩
  have hyb : F.Adj y b := deleteEdges_adj.mpr
    ⟨v.property, by simp [a,b,y,huvne.symm]⟩
  exact isBridge_iff.mp hbridge (hax.reachable.trans (hxy.reachable.trans hyb.reachable))

private theorem cycle_lengths (C : cycles G) (v : V) (p : G.Walk v v) (hp : p.IsCycle)
    (hC : C.val = p.edgeSet) : C.val.ncard = p.length := by
  classical
  have he : p.edgeSet = (p.edges.toFinset : Set (Sym2 V)) := by ext e; simp
  rw [hC, he, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
    Walk.length_edges]

theorem cycle_edge_card (m : ℕ) : (cycleGraph (m+3)).edgeSet.ncard = m+3 := by
  classical
  have hh := (cycleGraph (m+3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hh
  rw [Set.ncard_eq_toFinset_card', ← edgeFinset]
  omega

/-- An induced cycle block is isomorphic to the Mathlib cycle of its edge-set size. -/
theorem cycle_block_iso [Finite V] (hG : EdgeCactus G) (hc : G.Connected) (C : cycles G) :
    Nonempty (G.induce (blockVerts G (.inl C)) ≃g cycleGraph C.val.ncard) := by
  classical
  let U := blockVerts G (.inl C)
  let H := G.induce U
  obtain ⟨v, p, hp, hC⟩ := C.property
  change C.val = p.edgeSet at hC
  have hlen := cycle_lengths C v p hp hC
  have hmin := hp.three_le_length
  have hU : ∀ z ∈ p.support, z ∈ U := by
    intro z hz
    obtain ⟨e, he, hze⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mp hz
    refine ⟨e, ?_, hze⟩
    change e ∈ C.val
    exact hC.symm ▸ he
  let q := p.induce U hU
  let k := C.val.ncard
  have hqm : q.map (Embedding.induce U).toHom = p := Walk.map_induce p hU
  have hq : q.IsCycle := Walk.IsCycle.of_map (hqm.symm ▸ hp)
  have hql : q.length = k := by
    have hh := congrArg Walk.length hqm
    rw [Walk.length_map] at hh
    exact hh.trans hlen.symm
  obtain ⟨f⟩ := (cycleGraph_isContained_iff (G := H) (n := k) (by dsimp [k]; omega)).mpr
    ⟨⟨v, hU v p.start_mem_support⟩, q, hq, hql⟩
  have hHle : (H.map (Function.Embedding.subtype U)).edgeSet ⊆ C.val := by
    intro e he
    rw [edgeSet_map] at he
    obtain ⟨d, hd, rfl⟩ := he
    induction d with
    | h x y =>
      exact (block_induced hG hc (.inl C) x y).mp hd
  have hHcard : H.edgeSet.ncard ≤ k := by
    have hh := Set.ncard_le_ncard hHle
    rw [edgeSet_map, Set.ncard_image_of_injective _ (Function.Embedding.injective _)] at hh
    exact hh
  have hCcard : (cycleGraph k).edgeSet.ncard = k := by
    have hk : k = (k-3)+3 := by dsimp [k]; omega
    conv_lhs => rw [hk]
    exact (cycle_edge_card (k-3)).trans hk.symm
  have hmaple : (cycleGraph k).map f.toEmbedding ≤ H :=
    map_le_of_le_comap (fun _ _ h => f.toHom.map_rel h)
  have hEqu : (cycleGraph k).map f.toEmbedding = H := by
    apply edgeSet_injective
    apply Set.eq_of_subset_of_ncard_le (edgeSet_mono hmaple)
    rw [edgeSet_map, Set.ncard_image_of_injective _ (Function.Embedding.injective _), hCcard]
    exact hHcard
  let fv : Fintype U := Fintype.ofFinite _
  have hvCard : Fintype.card (Fin k) = Fintype.card U := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact (NativeIncidence.card_cycle_block C).symm
  have hf : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hvCard⟩
  let e := Equiv.ofBijective f hf
  refine ⟨(show cycleGraph k ≃g H from { toEquiv := e, map_rel_iff' := ?_ }).symm⟩
  intro a b
  rw [← hEqu]
  exact (SimpleGraph.Embedding.map f.toEmbedding _).map_adj_iff

/-- An induced bridge block is an edge on two vertices. -/
theorem bridge_block_iso (e : bridges G) :
    Nonempty (G.induce (blockVerts G (.inr e)) ≃g (⊤ : SimpleGraph (Fin 2))) := by
  classical
  obtain ⟨d, hd⟩ := e
  induction d with
  | h a b =>
    let B : Block G := .inr ⟨s(a,b), hd⟩
    have ha : a ∈ blockVerts G B := ⟨s(a,b), rfl, by simp⟩
    have hb : b ∈ blockVerts G B := ⟨s(a,b), rfl, by simp⟩
    have habAdj : G.Adj a b := hd.1
    have hab : a ≠ b := habAdj.ne
    have sides (v : blockVerts G B) : v.val = a ∨ v.val = b := by
      obtain ⟨d, he, hm⟩ := v.property
      change d ∈ ({s(a,b)} : Set (Sym2 V)) at he
      rw [Set.mem_singleton_iff.mp he, Sym2.mem_iff] at hm
      exact hm
    let f : Fin 2 → blockVerts G B := fun x => if x = 0 then ⟨a,ha⟩ else ⟨b,hb⟩
    have hf0 : f 0 = ⟨a, ha⟩ := by simp [f]
    have hf1 : f 1 = ⟨b, hb⟩ := by simp [f]
    have hf : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro x y h
        have hx : x = 0 ∨ x = 1 := by omega
        have hy : y = 0 ∨ y = 1 := by omega
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rfl
        · exact (hab (congrArg Subtype.val (hf0.symm.trans (h.trans hf1)))).elim
        · exact (hab (congrArg Subtype.val (hf0.symm.trans (h.symm.trans hf1)))).elim
        · rfl
      · intro v
        rcases sides v with h | h
        · exact ⟨0, hf0.trans (Subtype.ext h.symm)⟩
        · exact ⟨1, hf1.trans (Subtype.ext h.symm)⟩
    let eqv := Equiv.ofBijective f hf
    refine ⟨(show (⊤ : SimpleGraph (Fin 2)) ≃g G.induce (blockVerts G B) from
      { toEquiv := eqv, map_rel_iff' := ?_ }).symm⟩
    intro x y
    change G.Adj (f x).val (f y).val ↔ x ≠ y
    have hx : x = 0 ∨ x = 1 := by omega
    have hy : y = 0 ∨ y = 1 := by omega
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [hf0, hf1, habAdj, habAdj.symm]

/-- Every native block induces a connected graph. -/
theorem block_connected [Finite V] (hG : EdgeCactus G) (hc : G.Connected) (B : Block G) :
    (G.induce (blockVerts G B)).Connected := by
  cases B with
  | inl C =>
    obtain ⟨f⟩ := cycle_block_iso hG hc C
    have h : 0 < C.val.ncard := by
      obtain ⟨v,p,hp,hC⟩ := C.property
      rw [cycle_lengths C v p hp hC]
      exact (by have hh := hp.three_le_length; omega)
    apply f.connected_iff.mpr
    rw [show C.val.ncard = (C.val.ncard - 1) + 1 by omega]
    exact connected_cycleGraph_add_one
  | inr e =>
    obtain ⟨f⟩ := bridge_block_iso e
    exact f.connected_iff.mpr connected_top

end D5.S3.Combinatorics.Graph.Cactus.NativeBlocks

open SimpleGraph
open scoped Sym2
open D5.S3.Combinatorics.Graph.Cactus.CycleEdgeFamilies
open D5.S3.Combinatorics.Graph.Cactus.NativeIncidence
open D5.S3.Combinatorics.Graph.Cactus.MarkedAttachments

namespace D5.S3.Combinatorics.Graph.Cactus.NativeCuts

variable {V : Type*} {G : SimpleGraph V}

/-- Removing the incidence between a vertex and a block selects a branch of the native tree. -/
def sever (G : SimpleGraph V) (r : V) (B : Block G) : SimpleGraph (V ⊕ Block G) :=
  (incidence G).deleteEdges {s(.inl r, .inr B)}

def trunk (G : SimpleGraph V) (r : V) (B : Block G) : Set V :=
  {v | (sever G r B).Reachable (.inl r) (.inl v)}

def branch (G : SimpleGraph V) (r : V) (B : Block G) : Set V :=
  insert r {v | (sever G r B).Reachable (.inr B) (.inl v)}

private theorem bridge_splits {X : Type*} {H : SimpleGraph X} (hc : H.Connected) (a b : X)
    (x : X) :
    (H.deleteEdges {s(a,b)}).Reachable a x ∨ (H.deleteEdges {s(a,b)}).Reachable b x := by
  classical
  have hx := (reachable_iff_reflTransGen a x).mp (hc a x)
  induction hx with
  | refl => exact Or.inl (.refl _)
  | @tail y z _ hyz ih =>
    by_cases he : s(y,z) = s(a,b)
    · rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr (.refl _)
      · exact Or.inl (.refl _)
    · have hh : (H.deleteEdges {s(a,b)}).Reachable y z :=
        (deleteEdges_adj.mpr ⟨hyz, fun h => he (Set.mem_singleton_iff.mp h)⟩).reachable
      exact ih.imp (fun h => h.trans hh) (fun h => h.trans hh)

/-- The two native sides cover the original carrier. -/
theorem trunk_union_branch (hG : EdgeCactus G) (hc : G.Connected) (r : V) (B : Block G) :
    trunk G r B ∪ branch G r B = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  exact (bridge_splits (incidence_connected hG hc) (.inl r) (.inr B) (.inl v)).imp id
    (Set.mem_insert_of_mem r)

private theorem sever_separates [Finite V] (hG : EdgeCactus G) (hc : G.Connected)
    {r : V} {B : Block G} (hr : r ∈ blockVerts G B) :
    ¬(sever G r B).Reachable (.inl r) (.inr B) :=
  isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp (incidence_isTree hG hc).isAcyclic
    (show (incidence G).Adj (.inl r) (.inr B) from hr))

private theorem reached_adj_in_sever {r u : V} {B C : Block G} (hu : u ≠ r ∨ C ≠ B)
    (hv : u ∈ blockVerts G C) : (sever G r B).Adj (.inl u) (.inr C) := by
  refine deleteEdges_adj.mpr ⟨hv, ?_⟩
  simp only [Set.mem_singleton_iff, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, false_and, or_false]
  exact fun h => hu.elim (fun hn => hn h.1) (fun hn => hn h.2)

/-- Cutting at a native incidence produces an actual one-vertex separation of the cactus. -/
theorem native_oneCut [Finite V] (hG : EdgeCactus G) (hc : G.Connected)
    {r : V} {B : Block G} (hr : r ∈ blockVerts G B) :
    OneCut G r (trunk G r B) (branch G r B) := by
  have hsep := sever_separates hG hc hr
  refine ⟨.refl _, Set.mem_insert _ _, ?_, ?_⟩
  · intro v hL hR
    rcases Set.mem_insert_iff.mp hR with h | h
    · exact h
    · exact (hsep (hL.trans h.symm)).elim
  · intro u v hL hR huv
    by_cases hu : u = r
    · exact Or.inl hu
    by_cases hv : v = r
    · exact Or.inr hv
    obtain ⟨C, he, _⟩ := existsUnique_block hG (show s(u,v) ∈ G.edgeSet from huv)
    have h1 := reached_adj_in_sever (B := B) (.inl hu) (show u ∈ blockVerts G C from ⟨_, he, by simp⟩)
    have h2 := reached_adj_in_sever (B := B) (.inl hv) (show v ∈ blockVerts G C from ⟨_, he, by simp⟩)
    have hB : (sever G r B).Reachable (.inr B) (.inl v) := (Set.mem_insert_iff.mp hR).resolve_left hv
    exact False.elim (hsep (hL.trans (h1.reachable.trans (h2.reachable.symm.trans hB.symm))))

/-- The two pieces at a native incidence are connected in the original induced graph. -/
theorem native_cut_connected [Finite V] (hG : EdgeCactus G) (hc : G.Connected)
    {r : V} {B : Block G} (hr : r ∈ blockVerts G B) :
    (G.induce (trunk G r B)).Connected ∧ (G.induce (branch G r B)).Connected := by
  apply (native_oneCut hG hc hr).connected_iff.mp
  rw [trunk_union_branch hG hc]
  exact G.induceUnivIso.connected_iff.mpr hc

/-- A cut places the selected block in the branch and the other incident blocks in the trunk. -/
theorem block_side {r : V} {B : Block G} :
    blockVerts G B ⊆ branch G r B ∧
      ∀ C : Block G, C ≠ B → r ∈ blockVerts G C → blockVerts G C ⊆ trunk G r B := by
  constructor
  · intro v hv
    by_cases h : v = r
    · exact h.symm ▸ Set.mem_insert _ _
    · exact Set.mem_insert_of_mem r (reached_adj_in_sever (.inl h) hv).reachable.symm
  · intro C hC hr v hv
    exact (reached_adj_in_sever (.inr hC) hr).reachable.trans
      (reached_adj_in_sever (.inr hC) hv).reachable.symm

end D5.S3.Combinatorics.Graph.Cactus.NativeCuts

namespace D5.S3.Combinatorics.Graph.Cactus.NativeIncidence

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

def Uniform (G : SimpleGraph V) (k : ℕ) : Prop := ∀ C ∈ cycles G, C.ncard = k

theorem uniform_iff_cycle_counts [Finite V] (k : ℕ) :
    Uniform G k ↔ ∀ j, j ≠ k → (cyclesOfLength G j).ncard = 0 := by
  constructor
  · intro h j hj
    apply (Set.ncard_eq_zero).mpr
    exact Set.eq_empty_iff_forall_notMem.mpr fun C hC => hj (hC.2.symm.trans (h C hC.1))
  · intro h C hC
    by_contra hn
    have he := (Set.ncard_eq_zero (s := cyclesOfLength G C.ncard)).mp (h _ hn)
    have hm : C ∈ cyclesOfLength G C.ncard := ⟨hC,rfl⟩
    simp [he] at hm

theorem uniform_cycles (h : Uniform G k) : cyclesOfLength G k = cycles G := by
  ext C
  exact ⟨And.left,fun hC => ⟨hC,h C hC⟩⟩

def HasParameters (H : SimpleGraph V) (k d : ℕ) : Prop :=
  H.Connected ∧ EdgeCactus H ∧ Uniform H k ∧ Nat.card (cycles H) = d

end D5.S3.Combinatorics.Graph.Cactus.NativeIncidence
