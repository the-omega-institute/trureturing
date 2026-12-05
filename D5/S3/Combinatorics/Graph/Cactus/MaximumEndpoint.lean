/- GID: D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Cactus/MaximumEndpoint
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected]
   utility: none
   digest: The bound is attained for every feasible order, and equality characterizes the canonical bundle up to isomorphism. -/

import D5.S3.Combinatorics.Graph.Cactus.BundleMaximum
import D5.S3.Combinatorics.Graph.Cactus.NativeIncidence
import D5.S3.Combinatorics.Graph.Cactus.Reattachment
import D5.S3.Combinatorics.Graph.Cactus.CycleEdgeFamilies
import D5.S3.Combinatorics.Graph.Cactus.MarkedAttachments
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! # Sharp maximum for cacti of prescribed cycle length

The bound is attained for every feasible order, and equality characterizes the canonical bundle up to isomorphism. This is part of the maximum direction of arXiv:2612.02504v1, §5.3(3).

admission_basis: escape-witness.
-/

set_option autoImplicit false

open SimpleGraph
open scoped Sym2
open D5.S3.Combinatorics.Graph.Cactus
open CycleEdgeFamilies NativeIncidence NativeBlocks NativeMaximum Reattachment BundleMaximum

namespace D5.S3.Combinatorics.Graph.Cactus.BundleIso

abbrev Index (d e : ℕ) := Fin d ⊕ Fin e

def size (m : ℕ) {d e : ℕ} : Index d e → ℕ
  | .inl _ => m + 3
  | .inr _ => 2

def zero (m : ℕ) {d e : ℕ} (i : Index d e) : Fin (size m i) :=
  ⟨0,by cases i <;> simp [size]⟩

def piece (m : ℕ) {d e : ℕ} (i : Index d e) : SimpleGraph (Fin (size m i)) :=
  match i with
  | .inl _ => cycleGraph (m+3)
  | .inr _ => ⊤

abbrev Carrier (m d e : ℕ) :=
  Option (Σ i : Index d e, {x : Fin (size m i) // x ≠ zero m i})

noncomputable def embed (m : ℕ) {d e : ℕ} (i : Index d e) :
    Fin (size m i) ↪ Carrier m d e := by
  classical
  refine ⟨fun x => if h : x = zero m i then none else some ⟨i,⟨x,h⟩⟩,?_⟩
  intro x y h
  dsimp only at h
  split at h <;> split at h
  · exact ‹x = zero m i›.trans ‹y = zero m i›.symm
  · contradiction
  · contradiction
  · have he := Sigma.mk.inj_iff.mp (Option.some.inj h)
    exact congrArg Subtype.val (eq_of_heq he.2)

noncomputable def bundle (m d e : ℕ) : SimpleGraph (Carrier m d e) :=
  ⨆ i : Index d e, (piece m i).map (embed m i)

private def cycleShift (m : ℕ) (r : Fin (m+3)) :
    cycleGraph (m+3) ≃g cycleGraph (m+3) where
  toEquiv := ⟨fun x => x-r,fun x => x+r,fun x => sub_add_cancel x r,fun x => add_sub_cancel_right x r⟩
  map_rel_iff' := by
    intro x y
    change (cycleGraph (m+3)).Adj (x-r) (y-r) ↔ _
    rw [cycleGraph_adj',cycleGraph_adj']
    rw [show x-r-(y-r) = x-y by abel,show y-r-(x-r) = y-x by abel]

private def edgeShift (r : Fin 2) :
    (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2)) where
  toEquiv := Equiv.swap r 0
  map_rel_iff' := by simp

variable {V : Type*} {G : SimpleGraph V} {r : V}

private theorem pointed_piece [Finite V] (hG : EdgeCactus G) (hc : G.Connected)
    {m d e : ℕ} (hu : Uniform G (m+3)) (hr : Center G r)
    (c : cycles G ≃ Fin d) (b : bridges G ≃ Fin e) (i : Index d e) :
    ∃ f : G.induce (blockVerts G ((Equiv.sumCongr c b).symm i)) ≃g piece m i,
      f ⟨r,hr _⟩ = zero m i := by
  cases i with
  | inl j =>
    let C := c.symm j
    change ∃ f : G.induce (blockVerts G (.inl C)) ≃g cycleGraph (m+3),
      f ⟨r,hr (.inl C)⟩ = (0 : Fin (m+3))
    have h : Nonempty (G.induce (blockVerts G (.inl C)) ≃g cycleGraph (m+3)) := by
      rw [← hu C.val C.property]
      exact cycle_block_iso hG hc C
    obtain ⟨f⟩ := h
    refine ⟨f.trans (cycleShift m (f ⟨r,hr (.inl C)⟩)),?_⟩
    change f ⟨r,hr (.inl C)⟩ - f ⟨r,hr (.inl C)⟩ = _
    exact sub_self _
  | inr j =>
    let E := b.symm j
    obtain ⟨f⟩ := bridge_block_iso E
    change ∃ g : G.induce (blockVerts G (.inr E)) ≃g (⊤ : SimpleGraph (Fin 2)),
      g ⟨r,hr (.inr E)⟩ = (0 : Fin 2)
    refine ⟨f.trans (edgeShift (f ⟨r,hr (.inr E)⟩)),?_⟩
    exact Equiv.swap_apply_left _ _

/-- A cactus whose blocks share a vertex is the explicit bundle of its cycle and edge blocks. -/
theorem canonical_iso [Finite V] (hG : EdgeCactus G) (hc : G.Connected)
    {m d e : ℕ} (hu : Uniform G (m+3)) (hr : Center G r)
    (hd : Nat.card (cycles G) = d) (he : Nat.card (bridges G) = e) :
    Nonempty (bundle m d e ≃g G) := by
  classical
  let c : cycles G ≃ Fin d := (Finite.equivFin _).trans (finCongr hd)
  let b : bridges G ≃ Fin e := (Finite.equivFin _).trans (finCongr he)
  let blocks : Index d e ≃ Block G := (Equiv.sumCongr c b).symm
  obtain ⟨f,hf⟩ := Classical.skolem.mp (pointed_piece hG hc hu hr c b)
  change ∀ i, f i ⟨r,hr (blocks i)⟩ = zero m i at hf
  let collapse : Carrier m d e → V
    | none => r
    | some z => (f z.1).symm z.2.val
  have hroot (i : Index d e) :
      (f i).symm (zero m i) = (⟨r,hr (blocks i)⟩ : blockVerts G (blocks i)) := by
    rw [← hf,(f i).symm_apply_apply]
  have haway (i : Index d e) {x : Fin (size m i)} (hx : x ≠ zero m i) :
      ((f i).symm x).val ≠ r := by
    intro h
    apply hx
    have h' : (f i).symm x = ⟨r,hr (blocks i)⟩ := Subtype.ext h
    rw [← hroot i] at h'
    exact (f i).symm.injective h'
  have hcomp (i : Index d e) (x : Fin (size m i)) :
      collapse (embed m i x) = ((f i).symm x).val := by
    by_cases h : x = zero m i
    · subst x
      simpa [embed,collapse] using (congrArg Subtype.val (hroot i)).symm
    · simp [embed,h,collapse]
  have hbij : Function.Bijective collapse := by
    constructor
    · intro x y h
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some v => exact (haway _ v.2.property h.symm).elim
      | some u =>
        cases y with
        | none => exact (haway _ u.2.property h).elim
        | some v =>
          rcases u with ⟨i,x⟩
          rcases v with ⟨j,y⟩
          change ((f i).symm x.val).val = ((f j).symm y.val).val at h
          obtain ⟨B,_,hB⟩ := existsUnique_block_at_vertex hG hc hr (haway i x.property)
          have hi := hB (blocks i) ((f i).symm x.val).property
          have hj := hB (blocks j) (h.symm ▸ ((f j).symm y.val).property)
          have hij := blocks.injective (hi.trans hj.symm)
          subst j
          have hxy : x = y := Subtype.ext ((f i).symm.injective (Subtype.ext h))
          subst y
          rfl
    · intro v
      by_cases hv : v = r
      · exact ⟨none,hv.symm⟩
      obtain ⟨B,hB,_⟩ := existsUnique_block_at_vertex hG hc hr hv
      let i := blocks.symm B
      have hi : v ∈ blockVerts G (blocks i) := by simpa [i] using hB
      exact ⟨embed m i (f i ⟨v,hi⟩),by rw [hcomp,(f i).symm_apply_apply]⟩
  refine ⟨{ toEquiv := Equiv.ofBijective collapse hbij, map_rel_iff' := ?_ }⟩
  intro x y
  change G.Adj (collapse x) (collapse y) ↔ (bundle m d e).Adj x y
  rw [bundle,iSup_adj]
  constructor
  · intro h
    obtain ⟨B,hB,_⟩ := existsUnique_block hG
      (show s(collapse x,collapse y) ∈ G.edgeSet from h)
    let i := blocks.symm B
    have hu : collapse x ∈ blockVerts G (blocks i) := by
      have : collapse x ∈ blockVerts G B := ⟨_,hB,by simp⟩
      simpa [i] using this
    have hv : collapse y ∈ blockVerts G (blocks i) := by
      have : collapse y ∈ blockVerts G B := ⟨_,hB,by simp⟩
      simpa [i] using this
    let x' := f i ⟨collapse x,hu⟩
    let y' := f i ⟨collapse y,hv⟩
    refine ⟨i,(map_adj _ _ _ _).mpr ⟨x',y',(f i).map_rel_iff.mpr h,?_,?_⟩⟩
    · apply hbij.1
      rw [hcomp]
      exact congrArg Subtype.val ((f i).symm_apply_apply ⟨collapse x,hu⟩)
    · apply hbij.1
      rw [hcomp]
      exact congrArg Subtype.val ((f i).symm_apply_apply ⟨collapse y,hv⟩)
  · rintro ⟨i,hi⟩
    obtain ⟨u,v,huv,rfl,rfl⟩ := (map_adj _ _ _ _).mp hi
    rw [hcomp,hcomp]
    exact (f i).symm.map_rel_iff.mpr huv

theorem maximum_iso [Finite V] {m d e : ℕ}
    (h : HasParameters G (m+3) d) (he : Nat.card V = 1 + e + d*(m+2)) :
    total G ≤ maximumValue (m+3) d e ∧
      (total G = maximumValue (m+3) d e ↔ Nonempty (bundle m d e ≃g G)) := by
  have hv : Nat.card V = 1 + e + d*(m+3-1) := by simpa using he
  obtain ⟨hle,heq⟩ := maximum (by omega) h hv
  obtain ⟨H,hH,hB,_⟩ := exists_maximizing_bundle h
  have bridges_eq {K : SimpleGraph V} (hK : HasParameters K (m+3) d) :
      Nat.card (bridges K) = e := by
    have hc := vertex_count hK.2.1 hK.1 (m+3) (by omega) hK.2.2.1
    rw [hv,hK.2.2.2] at hc
    omega
  obtain ⟨s,hs⟩ := hB
  obtain ⟨F⟩ := canonical_iso hH.2.1 hH.1 hH.2.2.1 hs hH.2.2.2 (bridges_eq hH)
  refine ⟨hle,⟨?_,?_⟩⟩
  · intro hh
    obtain ⟨r,hr⟩ := heq.mp hh
    exact canonical_iso h.2.1 h.1 h.2.2.1 hr h.2.2.2 (bridges_eq h)
  · rintro ⟨E⟩
    have hcount : total H = total G :=
      BlockCounts.total_local (H.induceUnivIso.trans (F.symm.trans E))
    exact hcount.symm.trans (bundle_value (by omega) hH hv ⟨s,hs⟩)

end D5.S3.Combinatorics.Graph.Cactus.BundleIso

open SimpleGraph
open scoped Sym2
open D5.S3.Combinatorics.Graph.Cactus
open CycleEdgeFamilies NativeIncidence NativeBlocks BundleIso MarkedAttachments CutCycles

namespace D5.S3.Combinatorics.Graph.Cactus.BundleFeasible

variable {m d e : ℕ}

private abbrev supports (m : ℕ) {d e : ℕ} (i : Index d e) := Set.range (embed m i)

private theorem embed_zero (i : Index d e) : embed m i (zero m i) = none := by
  simp [embed]

private theorem support_some {i j : Index d e} {z : {x : Fin (size m i) // x ≠ zero m i}} :
    some (⟨i,z⟩ : Σ i : Index d e, {x : Fin (size m i) // x ≠ zero m i}) ∈ supports m j ↔ i = j := by
  classical
  constructor
  · rintro ⟨x,hx⟩
    change (if h : x = zero m j then (none : Carrier m d e) else some ⟨j,⟨x,h⟩⟩) = some ⟨i,z⟩ at hx
    split at hx
    · contradiction
    · exact (congrArg Sigma.fst (Option.some.inj hx)).symm
  · rintro rfl
    exact ⟨z.val,by simp [embed,z.property]⟩

private theorem support_inter {i j : Index d e} (h : i ≠ j) {v : Carrier m d e}
    (hi : v ∈ supports m i) (hj : v ∈ supports m j) : v = none := by
  cases v with
  | none => rfl
  | some x => exact (h ((support_some.mp hi).symm.trans (support_some.mp hj))).elim

private theorem bundle_adj {u v : Carrier m d e} :
    (bundle m d e).Adj u v ↔ ∃ i : Index d e, ((piece m i).map (embed m i)).Adj u v :=
  iSup_adj

private theorem endpoints {i : Index d e} {x y : Carrier m d e}
    (h : ((piece m i).map (embed m i)).Adj x y) :
    x ∈ supports m i ∧ y ∈ supports m i := by
  obtain ⟨u,v,_,hu,hv⟩ := (map_adj _ _ _ _).mp h
  exact ⟨⟨u,hu⟩,⟨v,hv⟩⟩

private theorem supported_adj (i : Index d e) {x y : Carrier m d e}
    (hx : x ∈ supports m i) (hy : y ∈ supports m i) (h : (bundle m d e).Adj x y) :
    ((piece m i).map (embed m i)).Adj x y := by
  obtain ⟨j,hj⟩ := bundle_adj.mp h
  by_cases he : i = j
  · exact he ▸ hj
  have he' := (support_inter he hx (endpoints hj).1).trans
    (support_inter he hy (endpoints hj).2).symm
  exact (h.ne he').elim

private noncomputable def embedHom (i : Index d e) : piece m i →g bundle m d e :=
  ⟨embed m i,fun h => bundle_adj.mpr ⟨i,map_adj_apply.mpr h⟩⟩

private theorem piece_connected (m : ℕ) (i : Index d e) : (piece m i).Connected := by
  cases i with
  | inl _ => exact connected_cycleGraph_add_one
  | inr _ =>
    change (⊤ : SimpleGraph (Fin 2)).Connected
    exact connected_top

theorem bundle_connected (m d e : ℕ) : (bundle m d e).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨none,fun v => ?_⟩
  cases v with
  | none => exact Reachable.refl _
  | some z =>
    rcases z with ⟨i,x⟩
    have h := ((piece_connected m i) (zero m i) x.val).map (embedHom i)
    change (bundle m d e).Reachable (embed m i (zero m i)) (embed m i x.val) at h
    rwa [embed_zero,show embed m i x.val = some ⟨i,x⟩ by simp [embed,x.property]] at h

private theorem piece_cut (i : Index d e) :
    OneCut (bundle m d e) none (supports m i) (insert none (supports m i)ᶜ) := by
  refine ⟨⟨zero m i,embed_zero i⟩,Set.mem_insert _ _,?_,?_⟩
  · intro x hx hy
    exact (Set.mem_insert_iff.mp hy).resolve_right (fun h => h hx)
  · intro x y hx hy h
    by_cases hxn : x = none
    · exact Or.inl hxn
    have hxy := bundle_adj.mp h
    obtain ⟨j,hj⟩ := hxy
    have he : i = j := by
      by_contra hn
      exact hxn (support_inter hn hx (endpoints hj).1)
    have hys : y ∈ supports m i := he.symm ▸ (endpoints hj).2
    exact Or.inr ((Set.mem_insert_iff.mp hy).resolve_right (fun hn => hn hys))

private noncomputable def pieceIso (i : Index d e) :
    piece m i ≃g (bundle m d e).induce (supports m i) where
  toEquiv := Equiv.ofInjective (embed m i) (embed m i).injective
  map_rel_iff' := by
    intro x y
    change (bundle m d e).Adj (embed m i x) (embed m i y) ↔ (piece m i).Adj x y
    exact ⟨fun h => map_adj_apply.mp (supported_adj i ⟨x,rfl⟩ ⟨y,rfl⟩ h),
      fun h => bundle_adj.mpr ⟨i,map_adj_apply.mpr h⟩⟩

private theorem map_edges {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {x y : V} (p : G.Walk x y) :
    (p.map f).edgeSet = Sym2.map f '' p.edgeSet := by
  ext E
  simp [Walk.edgeSet,Walk.edges_map]

private theorem map_cycles {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {E : Set (Sym2 V)} (hE : E ∈ cycles G) :
    Sym2.map f '' E ∈ cycles H := by
  obtain ⟨u,p,hp,rfl⟩ := hE
  exact ⟨f u,p.map f,hp.map hf,(map_edges f p).symm⟩

private theorem piece_cycle {E : Set (Sym2 (Carrier m d e))}
    (hE : E ∈ cycles (bundle m d e)) :
    ∃ i : Index d e, ∃ D ∈ cycles (piece m i), E = Sym2.map (embed m i) '' D := by
  classical
  obtain ⟨u,p,hp,rfl⟩ := hE
  have hs : ∃ v ∈ p.support, v ≠ (none : Carrier m d e) := by
    cases p with
    | nil => exact (hp.not_nil (by simp)).elim
    | cons =>
      rename_i v h w
      by_cases hu : u = none
      · refine ⟨v,by simp,?_⟩
        exact fun e => h.ne (hu.trans e.symm)
      · exact ⟨u,by simp,hu⟩
  obtain ⟨v,hv,hne⟩ := hs
  cases v with
  | none => exact (hne rfl).elim
  | some z =>
    rcases z with ⟨i,x⟩
    have hmem : some ⟨i,x⟩ ∈ supports m i := support_some.mpr rfl
    have hU : ∀ z ∈ p.support, z ∈ supports m i ∪ insert none (supports m i)ᶜ := by
      intro w _
      by_cases hw : w ∈ supports m i
      · exact Or.inl hw
      · exact Or.inr (Set.mem_insert_of_mem _ hw)
    have hside := (cycle_support_at_cut (piece_cut i) p hp hU).resolve_right
      (fun h => hne ((Set.mem_insert_iff.mp (h _ hv)).resolve_right (fun hh => hh hmem)))
    let q := p.induce _ hside
    let f := (pieceIso (m := m) i).symm.toHom
    have hmap := Walk.map_induce (s := supports m i) p hside
    have hq : q.IsCycle := Walk.IsCycle.of_map (f := (Embedding.induce _).toHom) (hmap.symm ▸ hp)
    let w := q.map f
    have hw : w.IsCycle := hq.map (pieceIso (m := m) i).symm.injective
    refine ⟨i,w.edgeSet,⟨_,w,hw,rfl⟩,?_⟩
    have ha := map_edges (Embedding.induce (G := bundle m d e) (supports m i)).toHom q
    rw [hmap] at ha
    change p.edgeSet = Sym2.map (embed m i) '' w.edgeSet
    rw [map_edges f q,Set.image_image]
    refine ha.trans ?_
    congr 1
    funext z
    induction z with
    | h a b =>
      have he (a : supports m i) : embed m i (f a) = a.val :=
        congrArg Subtype.val ((pieceIso (m := m) i).apply_symm_apply a)
      simp [he]

private theorem cycle_piece_unique (n : ℕ) :
    cycles (cycleGraph (n+3)) = {(cycleGraph (n+3)).edgeSet} := by
  classical
  let G := cycleGraph (n+3)
  have hcyc : G.IsCycles := by
    intro v _
    rw [Set.ncard_eq_toFinset_card',← neighborFinset,← degree]
    exact cycleGraph_degree_three_le
  have full (u : Fin (n+3)) (p : G.Walk u u) (hp : p.IsCycle) : p.edgeSet = G.edgeSet := by
    have extend {a b : Fin (n+3)} (q : G.Walk a b) (ha : a ∈ p.toSubgraph.verts) :
        b ∈ p.toSubgraph.verts := by
      induction q with
      | nil => exact ha
      | cons hadj _ ih =>
        exact ih (p.toSubgraph.edge_vert ((hp.adj_toSubgraph_iff_of_isCycles hcyc ha _).mpr hadj).symm)
    have hverts (v : Fin (n+3)) : v ∈ p.toSubgraph.verts := by
      obtain ⟨q⟩ := (connected_cycleGraph_add_one (n := n+2) : G.Connected) u v
      exact extend q (p.mem_verts_toSubgraph.mpr p.start_mem_support)
    rw [← p.edgeSet_toSubgraph]
    ext uv
    induction uv with
    | h v w => exact hp.adj_toSubgraph_iff_of_isCycles hcyc (hverts v) w
  ext E
  constructor
  · rintro ⟨u,p,hp,rfl⟩
    exact full u p hp
  · intro he
    have he' : E = G.edgeSet := he
    exact ⟨0,cycleGraph.cycle n,cycleGraph.isCycle_cycle,he'.trans
      (full _ _ cycleGraph.isCycle_cycle).symm⟩

private theorem edge_no_cycles : cycles (⊤ : SimpleGraph (Fin 2)) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro E ⟨u,p,hp,rfl⟩
  have h := hp.isPath_tail.support_nodup
  have hlen := hp.three_le_length
  have hcard := List.Nodup.length_le_card h
  have htail := Walk.length_tail_add_one hp.not_nil
  rw [Fintype.card_fin,Walk.length_support] at hcard
  omega

private def cycleEdges (m d e : ℕ) (i : Fin d) : Set (Sym2 (Carrier m d e)) :=
  Sym2.map (embed m (.inl i)) '' (cycleGraph (m+3)).edgeSet

private theorem bundle_cycles (m d e : ℕ) :
    cycles (bundle m d e) = Set.range (cycleEdges m d e) := by
  ext E
  constructor
  · intro hE
    obtain ⟨i,D,hD,rfl⟩ := piece_cycle hE
    cases i with
    | inl i =>
      change D ∈ cycles (cycleGraph (m+3)) at hD
      rw [cycle_piece_unique] at hD
      exact ⟨i,congrArg (fun D => Sym2.map (embed m (Sum.inl i)) '' D)
        (Set.mem_singleton_iff.mp hD).symm⟩
    | inr i =>
      change D ∈ cycles (⊤ : SimpleGraph (Fin 2)) at hD
      rw [edge_no_cycles] at hD
      exact hD.elim
  · rintro ⟨i,rfl⟩
    exact map_cycles (embedHom (.inl i)) (embed m (.inl i)).injective
      (by change (cycleGraph (m+3)).edgeSet ∈ cycles (cycleGraph (m+3));
          rw [cycle_piece_unique]; rfl)

private theorem cycleEdges_card (i : Fin d) : (cycleEdges m d e i).ncard = m+3 := by
  exact (Set.ncard_image_of_injective _ (Sym2.map.injective (embed m (.inl i)).injective)).trans
    (cycle_edge_card m)

private theorem cycleEdges_disjoint {i j : Fin d} (hne : i ≠ j) :
    Disjoint (cycleEdges m d e i) (cycleEdges m d e j) := by
  apply Set.disjoint_left.mpr
  rintro E ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
  induction a with
  | h x y =>
    induction b with
    | h u v =>
      have hn : (Sum.inl i : Index d e) ≠ Sum.inl j := fun h => hne (Sum.inl.inj h)
      have hx : embed m (.inl i) x ∈ supports m (.inl j) := by
        obtain h | h := Sym2.eq_iff.mp he
        · exact ⟨u,h.1⟩
        · exact ⟨v,h.2⟩
      have hy : embed m (.inl i) y ∈ supports m (.inl j) := by
        obtain h | h := Sym2.eq_iff.mp he
        · exact ⟨v,h.2⟩
        · exact ⟨u,h.1⟩
      exact (show (cycleGraph (m+3)).Adj x y from ha).ne
        ((embed m (.inl i)).injective ((support_inter hn ⟨x,rfl⟩ hx).trans
          (support_inter hn ⟨y,rfl⟩ hy).symm))

theorem bundle_parameters (m d e : ℕ) : HasParameters (bundle m d e) (m+3) d := by
  refine ⟨bundle_connected m d e,?_,?_,?_⟩
  · intro E hE F hF hne
    rw [bundle_cycles] at hE hF
    obtain ⟨i,rfl⟩ := hE
    obtain ⟨j,rfl⟩ := hF
    exact cycleEdges_disjoint (fun h => hne (congrArg (cycleEdges m d e) h))
  · intro E hE
    rw [bundle_cycles] at hE
    obtain ⟨i,rfl⟩ := hE
    exact cycleEdges_card i
  · have h : Function.Injective (cycleEdges m d e) := by
      intro i j h
      by_contra hne
      have hd : Disjoint (cycleEdges m d e i) (cycleEdges m d e j) := cycleEdges_disjoint hne
      rw [← h,disjoint_self] at hd
      have hc := cycleEdges_card (m := m) (e := e) i
      rw [show cycleEdges m d e i = ∅ from hd,Set.ncard_empty] at hc
      omega
    rw [Nat.card_coe_set_eq,bundle_cycles,← Set.image_univ,
      Set.ncard_image_of_injective _ h,Set.ncard_univ,Nat.card_fin]

theorem bundle_order (m d e : ℕ) : Nat.card (Carrier m d e) = 1 + e + d*(m+2) := by
  classical
  have h (i : Index d e) : Nat.card {x : Fin (size m i) // x ≠ zero m i} = size m i - 1 := by
    have hs := Nat.card_congr (Equiv.sumCompl (fun x : Fin (size m i) => x = zero m i))
    have : Subsingleton {x : Fin (size m i) // x = zero m i} :=
      ⟨fun u v => Subtype.ext (u.property.trans v.property.symm)⟩
    rw [Nat.card_sum,Nat.card_of_subsingleton (⟨zero m i,rfl⟩ :
      {x : Fin (size m i) // x = zero m i}),Nat.card_fin] at hs
    change 1 + Nat.card {x : Fin (size m i) // x ≠ zero m i} = size m i at hs
    omega
  have hC (i : Fin d) :
      Nat.card {x : Fin (size m (Sum.inl i : Index d e)) // x ≠ zero m (Sum.inl i)} = m+2 := by
    refine (h (Sum.inl i)).trans ?_
    change m+3-1 = m+2
    omega
  have hE (i : Fin e) :
      Nat.card {x : Fin (size m (Sum.inr i : Index d e)) // x ≠ zero m (Sum.inr i)} = 1 :=
    h (Sum.inr i)
  rw [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card,
    Nat.card_sigma,Fintype.sum_sum_type]
  simp only [hC,hE,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_id]
  omega

end D5.S3.Combinatorics.Graph.Cactus.BundleFeasible

open SimpleGraph
open D5.S3.Combinatorics.Graph.Cactus
open CycleEdgeFamilies NativeIncidence Reattachment MarkedAttachments
open BundleMaximum BundleIso BundleFeasible

namespace D5.S3.Combinatorics.Graph.Cactus.MaximumEndpoint

variable {V : Type*} {G : SimpleGraph V}

theorem parameters_iso {W : Type*} [Finite V] [Finite W] {H : SimpleGraph W}
    {k d : ℕ} (f : G ≃g H) (h : HasParameters G k d) : HasParameters H k d := by
  obtain ⟨hc,hG,hu,hd⟩ := h
  have hu' : Uniform H k := (uniform_iff_cycle_counts k).mpr fun j hj =>
    (cycle_count_iso f j).symm.trans ((uniform_iff_cycle_counts k).mp hu j hj)
  refine ⟨f.connected_iff.mp hc,(edgeCactus_iso f).mp hG,hu',?_⟩
  rw [Nat.card_coe_set_eq,← uniform_cycles hu',← cycle_count_iso f,
    uniform_cycles hu,← Nat.card_coe_set_eq,hd]

/-- Order n and d cycles of length k determine a unique maximizing isomorphism class. -/
theorem first_maximum [Finite V] {n k d : ℕ} (hk : 3 ≤ k)
    (h : HasParameters G k d) (hn : Nat.card V = n) :
    let e := n - 1 - d*(k-1)
    total G ≤ maximumValue k d e ∧
      (total G = maximumValue k d e ↔ Nonempty (bundle (k-3) d e ≃g G)) := by
  obtain ⟨m,rfl⟩ : ∃ m, k = m+3 := ⟨k-3,by omega⟩
  have horder := NativeIncidence.vertex_count h.2.1 h.1 (m+3) (by omega) h.2.2.1
  rw [hn,h.2.2.2] at horder
  have he : n - 1 - d*(m+3-1) = Nat.card (NativeIncidence.bridges G) := by omega
  dsimp only
  rw [he,show m+3-3 = m by omega]
  apply maximum_iso h
  rw [hn,horder]
  rfl

/-- Every numerically feasible triple is attained on exactly n labeled vertices. -/
theorem attains_first_maximum {n k d : ℕ} (hk : 3 ≤ k) (hn : 1 + d*(k-1) ≤ n) :
    let e := n - 1 - d*(k-1)
    ∃ H : SimpleGraph (Fin n), HasParameters H k d ∧ total H = maximumValue k d e ∧
      Nonempty (bundle (k-3) d e ≃g H) := by
  obtain ⟨m,rfl⟩ : ∃ m, k = m+3 := ⟨k-3,by omega⟩
  let e := n - 1 - d*(m+3-1)
  have h₁ : Nat.card (Carrier m d e) = n := by
    rw [bundle_order]
    have h₂ : m+3-1 = m+2 := by omega
    rw [h₂] at hn
    dsimp [e]
    omega
  let f : Carrier m d e ≃ Fin n := (Finite.equivFin _).trans (finCongr h₁)
  let H := (bundle m d e).map f
  let iso : bundle m d e ≃g H := SimpleGraph.Iso.map f _
  have hp : HasParameters H (m+3) d := parameters_iso iso (bundle_parameters m d e)
  dsimp only
  change ∃ H : SimpleGraph (Fin n), HasParameters H (m+3) d ∧
    total H = maximumValue (m+3) d e ∧ Nonempty (bundle (m+3-3) d e ≃g H)
  rw [show m+3-3 = m by omega]
  have hmax := first_maximum (by omega) hp (Nat.card_fin n)
  exact ⟨H,hp,hmax.2.mpr ⟨iso⟩,⟨iso⟩⟩

end D5.S3.Combinatorics.Graph.Cactus.MaximumEndpoint
