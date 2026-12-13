/- GID: D5/S3/Combinatorics/Graph/BlockIncidence/Sectors
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Projection of core sectors to induced subgraphs. -/

import D5.S3.Combinatorics.Graph.BlockIncidence.Separations

/-! # Projection of core sectors to induced subgraphs -/

open SimpleGraph
open D5.S3.Combinatorics.Graph.UnicyclicMinimization
  (BridgeSplit OnePoint connectedSetCount connectedSetsCard rootedCount)

namespace D5.S3.Combinatorics.Graph

universe u
variable {V : Type u}

namespace BlockIncidence

section SectorProjection

variable {G : SimpleGraph V} (D : BlockIncidence G)
variable {x : V} {i : D.Index}

/-- The core retains exactly the deleted-edge reachability of its nodes. -/
theorem core_delete_reachable_iff
    (hx : InTwoBags D.bag x) (hi : D.IsInnerBlock i) (hxi : x ∈ D.bag i)
    (a b : D.coreNodes) :
    (((incidenceGraph D.bag).induce D.coreNodes).deleteEdges
        {s(⟨.inl x, hx⟩, ⟨.inr i, hi⟩)}).Reachable a b ↔
      (D.deleteIncidenceEdge x i).Reachable a.val b.val := by
  let H := (incidenceGraph D.bag).induce D.coreNodes
  let u : D.coreNodes := ⟨.inl x, hx⟩
  let v : D.coreNodes := ⟨.inr i, hi⟩
  let K := H.deleteEdges {s(u, v)}
  have huv : H.Adj u v := hxi
  have hb := isAcyclic_iff_forall_adj_isBridge.mp (D.core_isTree hx).isAcyclic huv
  have hb' := isAcyclic_iff_forall_adj_isBridge.mp D.isTree.isAcyclic
    (show (incidenceGraph D.bag).Adj u.val v.val from hxi)
  let f : K →g D.deleteIncidenceEdge x i :=
    ⟨Subtype.val, fun {p q} hpq => by
      obtain ⟨hpq, hdel⟩ := deleteEdges_adj.mp hpq
      refine deleteEdges_adj.mpr ⟨hpq, fun he => hdel ?_⟩
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with h | h
      · exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
          (Or.inl ⟨Subtype.ext h.1, Subtype.ext h.2⟩))
      · exact Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
          (Or.inr ⟨Subtype.ext h.1, Subtype.ext h.2⟩))⟩
  change K.Reachable a b ↔ _
  refine ⟨fun h => h.map f, fun h => ?_⟩
  have split (w : D.coreNodes) : K.Reachable u w ∨ K.Reachable v w := by
    by_cases hw : K.Reachable u w
    · exact Or.inl hw
    · exact Or.inr ((Set.ext_iff.mp
        (BridgeSplit.ofBridge_compl_eq (D.core_isTree hx).connected huv hb) w).mp hw)
  rcases split a with ha | ha <;> rcases split b with hb₁ | hb₁
  · exact ha.symm.trans hb₁
  · exact (isBridge_iff.mp hb' ((ha.map f).trans (h.trans (hb₁.map f).symm))).elim
  · exact (isBridge_iff.mp hb' ((hb₁.map f).trans (h.symm.trans (ha.map f).symm))).elim
  · exact ha.symm.trans hb₁

/-- Project a component of a deleted incidence edge onto original vertices,
retaining the vertex of attachment. -/
def sectorVertices (x : V) (i : D.Index) (a : V ⊕ D.Index) : Set V :=
  insert x {w | (D.deleteIncidenceEdge x i).Reachable a (.inl w)}

theorem sectorVertices_cut_eq_vertexSide :
    D.sectorVertices x i (.inl x) = D.vertexSide x i := by
  ext w
  change (w = x ∨ (D.deleteIncidenceEdge x i).Reachable (.inl x) (.inl w)) ↔ _
  exact ⟨fun h => h.elim (fun e => e.symm ▸ Reachable.rfl) id, Or.inr⟩

private theorem reachable_bag_of_mem {a : V ⊕ D.Index} {v : V} {j : D.Index}
    (hv : (D.deleteIncidenceEdge x i).Reachable a (.inl v))
    (hvj : v ∈ D.bag j) (h : v ≠ x ∨ j ≠ i) :
    (D.deleteIncidenceEdge x i).Reachable a (.inr j) := by
  apply hv.trans
  apply Adj.reachable
  refine deleteEdges_adj.mpr ⟨hvj, fun he => ?_⟩
  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with he | he
  · exact h.elim (fun hn => hn (Sum.inl.inj he.1)) (fun hn => hn (Sum.inr.inj he.2))
  · exact Sum.inl_ne_inr he.1

private theorem reachable_vertex_of_mem {a : V ⊕ D.Index} {v : V} {j : D.Index}
    (hj : (D.deleteIncidenceEdge x i).Reachable a (.inr j))
    (hvj : v ∈ D.bag j) (h : v ≠ x ∨ j ≠ i) :
    (D.deleteIncidenceEdge x i).Reachable a (.inl v) := by
  have he : (D.deleteIncidenceEdge x i).Reachable (.inl v) (.inr j) :=
    D.reachable_bag_of_mem Reachable.rfl hvj h
  exact hj.trans he.symm

private theorem bag_subset_sectorVertices {a : V ⊕ D.Index} {j : D.Index}
    (hj : (D.deleteIncidenceEdge x i).Reachable a (.inr j)) :
    D.bag j ⊆ D.sectorVertices x i a := by
  intro v hv
  by_cases h : v = x
  · exact Set.mem_insert_iff.mpr (Or.inl h)
  · exact Set.mem_insert_iff.mpr (Or.inr (D.reachable_vertex_of_mem hj hv (Or.inl h)))

private theorem exists_cut_mem_bag (hx : InTwoBags D.bag x) (j : D.Index) :
    ∃ v, InTwoBags D.bag v ∧ v ∈ D.bag j := by
  by_contra! h
  have hstay : ∀ ⦃b c : V ⊕ D.Index⦄, (incidenceGraph D.bag).Adj b c →
      (b = .inr j ∨ ∃ v ∈ D.bag j, b = .inl v) →
      (c = .inr j ∨ ∃ v ∈ D.bag j, c = .inl v) := by
    rintro b c hbc (rfl | ⟨v, hv, rfl⟩)
    · rcases c with w | k
      · exact Or.inr ⟨w, hbc, rfl⟩
      · exact hbc.elim
    · rcases c with w | k
      · exact hbc.elim
      · exact Or.inl (congrArg Sum.inr (by
          by_contra hne
          exact h v ⟨k, j, hne, hbc, hv⟩ hv))
  have stays {b : V ⊕ D.Index} (hr : Relation.ReflTransGen (incidenceGraph D.bag).Adj (.inr j) b) :
      b = .inr j ∨ ∃ v ∈ D.bag j, b = .inl v := by
    induction hr with
    | refl => exact Or.inl rfl
    | tail _ e ih => exact hstay e ih
  rcases stays ((reachable_iff_reflTransGen _ _).mp (D.isTree.connected (.inr j) (.inl x))) with
    hne | ⟨v, hv, he⟩
  · exact Sum.inl_ne_inr hne
  · exact h v (Sum.inl.inj he ▸ hx) hv

/-- In a component whose inner bags contain only cut vertices and whose leaf
bags attach at a single terminal cut, the only vertices away from the
attachment are sector cuts and vertices of the terminal flower. -/
theorem sectorVertices_eq_cuts_union_flower [Finite V] (hG : G.Connected)
    {a : V ⊕ D.Index} {t : V} (hx : InTwoBags D.bag x)
    (hi : D.IsInnerBlock i) (ht : InTwoBags D.bag t)
    (ht' : (D.deleteIncidenceEdge x i).Reachable a (.inl t))
    (hinner : ∀ j, (D.deleteIncidenceEdge x i).Reachable a (.inr j) →
      D.IsInnerBlock j → ∀ v ∈ D.bag j, InTwoBags D.bag v)
    (hleaf : ∀ v j, InTwoBags D.bag v → D.IsLeafAt v j →
      (D.deleteIncidenceEdge x i).Reachable a (.inl v) → v = t) :
    D.sectorVertices x i a =
      insert x ({v | InTwoBags D.bag v ∧
        (D.deleteIncidenceEdge x i).Reachable a (.inl v)} ∪ D.flower t) := by
  ext v
  by_cases hvx : v = x
  · subst v
    simp [sectorVertices]
  simp only [sectorVertices, Set.mem_insert_iff, hvx, false_or, Set.mem_union,
    Set.mem_ofPred_eq]
  constructor
  · intro hv
    by_cases hcut : InTwoBags D.bag v
    · exact Or.inl ⟨hcut, hv⟩
    · have hnt : Nontrivial V := by
        obtain ⟨k, l, hkl, hxk, hxl⟩ := hx
        let := nontrivial_of_two_le (D.block k).card
        exact Subtype.val_injective.nontrivial (α := D.bag k)
      let := hnt
      obtain ⟨j, hvj⟩ := D.vertex_mem_bag hG v
      have hj := D.reachable_bag_of_mem hv hvj (Or.inl hvx)
      have hnj : ¬ D.IsInnerBlock j := fun hh => hcut (hinner j hj hh v hvj)
      obtain ⟨w, hw, hwj⟩ := D.exists_cut_mem_bag hx j
      have hji : j ≠ i := fun he => hnj (he.symm ▸ hi)
      have hw' := D.reachable_vertex_of_mem hj hwj (Or.inr hji)
      have hwt := hleaf w j hw ⟨hwj, hnj⟩ hw'
      exact Or.inr (Set.mem_insert_of_mem _ ⟨j, ⟨hwt ▸ hwj, hnj⟩, hvj⟩)
  · rintro (⟨_, hv⟩ | hv)
    · exact hv
    · rcases Set.mem_insert_iff.mp hv with rfl | ⟨j, hj, hvj⟩
      · exact ht'
      · have hji : j ≠ i := fun he => hj.2 (he.symm ▸ hi)
        have hj' := D.reachable_bag_of_mem ht' hj.1 (Or.inr hji)
        exact D.reachable_vertex_of_mem hj' hvj (Or.inl hvx)

/-- Every edge incident to an exclusive flower vertex lies in its leaf bag. -/
theorem flower_adj_mem {t v w : V} (ht : InTwoBags D.bag t)
    (hv : v ∈ D.flower t) (hne : v ≠ t) (ha : G.Adj v w) :
    w ∈ D.flower t := by
  obtain ⟨j, hj, hvj⟩ := (Set.mem_insert_iff.mp hv).resolve_left hne
  obtain ⟨k, hvk, hwk⟩ := D.cover_edge ha
  have hkj := hj.unique_bag_other ht hvj hne hvk
  exact Set.mem_insert_of_mem _ ⟨j, hj, hkj ▸ hwk⟩

/-- The edges of a projected sector are exactly the flower edges and the
edges carried by its inner bags, when those bags are two-vertex edges
and all its leaf bags attach at the terminal cut. -/
theorem sector_adj_iff {a : V ⊕ D.Index} {t v w : V}
    (hx : InTwoBags D.bag x) (hi : D.IsInnerBlock i)
    (hv : v ∈ D.sectorVertices x i a) (hw : w ∈ D.sectorVertices x i a)
    (hinner : ∀ j, (D.deleteIncidenceEdge x i).Reachable a (.inr j) →
      D.IsInnerBlock j → ∀ v w, v ∈ D.bag j → w ∈ D.bag j → v ≠ w → G.Adj v w)
    (hleaf : ∀ v j, InTwoBags D.bag v → D.IsLeafAt v j →
      (D.deleteIncidenceEdge x i).Reachable a (.inl v) → v = t) :
    G.Adj v w ↔ (G.Adj v w ∧ v ∈ D.flower t ∧ w ∈ D.flower t) ∨
      (v ≠ w ∧ ∃ j, (D.deleteIncidenceEdge x i).Reachable a (.inr j) ∧
        D.IsInnerBlock j ∧ v ∈ D.bag j ∧ w ∈ D.bag j) := by
  classical
  constructor
  · intro ha
    obtain ⟨j, hvj, hwj⟩ := D.cover_edge ha
    have hj : (D.deleteIncidenceEdge x i).Reachable a (.inr j) := by
      by_cases hvx : v = x
      · have hwx : w ≠ x := hvx ▸ ha.ne.symm
        exact D.reachable_bag_of_mem ((Set.mem_insert_iff.mp hw).resolve_left hwx) hwj (Or.inl hwx)
      · exact D.reachable_bag_of_mem ((Set.mem_insert_iff.mp hv).resolve_left hvx) hvj (Or.inl hvx)
    by_cases hji : D.IsInnerBlock j
    · exact Or.inr ⟨ha.ne, j, hj, hji, hvj, hwj⟩
    · obtain ⟨r, hr, hrj⟩ := D.exists_cut_mem_bag hx j
      have hne : j ≠ i := fun h => hji (h.symm ▸ hi)
      have he := hleaf r j hr ⟨hrj, hji⟩ (D.reachable_vertex_of_mem hj hrj (Or.inr hne))
      have hf : D.IsLeafAt t j := ⟨he ▸ hrj, hji⟩
      exact Or.inl ⟨ha, Set.mem_insert_of_mem _ ⟨j, hf, hvj⟩, Set.mem_insert_of_mem _ ⟨j, hf, hwj⟩⟩
  · rintro (⟨ha, _, _⟩ | ⟨hne, j, hj, hji, hvj, hwj⟩)
    · exact ha
    · exact hinner j hj hji v w hvj hwj hne

private theorem path_entry_eq_end {n : ℕ} (r : Fin (n + 1))
    (h : ((pathGraph (n + 1)).neighborSet r).ncard ≤ 1) :
    r = 0 ∨ r = Fin.last n := by
  by_contra! hn
  have h₀ : r.val ≠ 0 := fun h => hn.1 (Fin.ext h)
  have hn' : r.val ≠ n := fun h => hn.2 (Fin.ext h)
  let a : Fin (n + 1) := ⟨r.val - 1, by omega⟩
  let b : Fin (n + 1) := ⟨r.val + 1, by omega⟩
  have ha : a ∈ (pathGraph (n + 1)).neighborSet r := pathGraph_adj.mpr (Or.inr (by
    change r.val - 1 + 1 = r.val
    omega))
  have hb : b ∈ (pathGraph (n + 1)).neighborSet r := pathGraph_adj.mpr (Or.inl rfl)
  have hab : a ≠ b := by
    intro he
    have hv : r.val - 1 = r.val + 1 := congrArg Fin.val he
    omega
  have hpair : ({a, b} : Set (Fin (n + 1))) ⊆ (pathGraph (n + 1)).neighborSet r := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact ha
    · exact (Set.mem_singleton_iff.mp hz).symm ▸ hb
  have htwo := Set.ncard_le_ncard hpair (Set.toFinite _)
  rw [Set.ncard_pair hab] at htwo
  omega

private def reversePath (n : ℕ) : pathGraph n ≃g pathGraph n where
  toEquiv := Fin.revPerm
  map_rel_iff' := by
    intro a b
    simp only [pathGraph_adj, Fin.revPerm_apply, Fin.val_rev]
    have ha := a.isLt
    have hb := b.isLt
    omega

/-- A path isomorphism with a distinguished vertex of degree at most one
can be oriented with that vertex first, including a singleton path. -/
theorem exists_path_iso_at_zero {W : Type*} [Finite W] {H : SimpleGraph W} {r : W} {n : ℕ}
    (e : pathGraph (n + 1) ≃g H) (hr : (H.neighborSet r).ncard ≤ 1) :
    ∃ f : pathGraph (n + 1) ≃g H, f 0 = r := by
  have h : ((pathGraph (n + 1)).neighborSet (e.symm r)).ncard ≤ 1 := by
    refine (Set.ncard_le_ncard_of_injOn e (fun y hy => ?_) e.injective.injOn).trans hr
    change H.Adj r (e y)
    rw [← e.apply_symm_apply r]
    exact e.map_rel_iff.mpr hy
  rcases path_entry_eq_end (e.symm r) h with h₀ | hn
  · exact ⟨e, h₀ ▸ e.apply_symm_apply r⟩
  · refine ⟨(reversePath (n + 1)).trans e, ?_⟩
    change e (Fin.rev 0) = r
    rw [show Fin.rev (0 : Fin (n + 1)) = Fin.last n from Fin.ext (by simp), ← hn]
    exact e.apply_symm_apply r

/-- The child component of a deleted edge of the induced core. -/
def outwardCore (b c : D.coreNodes) : Set D.coreNodes :=
  {z | (((incidenceGraph D.bag).induce D.coreNodes).deleteEdges {s(b, c)}).Reachable c z}

private theorem parent_not_mem_outwardCore {b c : D.coreNodes}
    (hT : ((incidenceGraph D.bag).induce D.coreNodes).IsTree)
    (hbc : ((incidenceGraph D.bag).induce D.coreNodes).Adj b c) :
    b ∉ D.outwardCore b c :=
  fun h => isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hbc) h.symm

private theorem outwardCore_neighbor {b c u v : D.coreNodes} (hu : u ∈ D.outwardCore b c)
    (ha : ((incidenceGraph D.bag).induce D.coreNodes).Adj u v) :
    v ∈ D.outwardCore b c ∨ (u = c ∧ v = b) := by
  by_cases hv : v ∈ D.outwardCore b c
  · exact Or.inl hv
  · have he : s(u, v) = s(b, c) := by
      by_contra hne
      exact hv (hu.trans (deleteEdges_adj.mpr ⟨ha, hne⟩).reachable)
    rcases Sym2.eq_iff.mp he with h | h
    · exact (hv (h.2.symm ▸ Reachable.rfl)).elim
    · exact Or.inr h

/-- An oriented core path has a terminal cut supporting a leaf bag. If the
other cuts with two core neighbors carry no leaves, every leaf on the
outward side is attached at this terminal cut. -/
theorem outwardCore_terminal {b c : D.coreNodes} {n : ℕ}
    (hT : ((incidenceGraph D.bag).induce D.coreNodes).IsTree)
    (hbc : ((incidenceGraph D.bag).induce D.coreNodes).Adj b c)
    (e : pathGraph (n + 1) ≃g ((incidenceGraph D.bag).induce D.coreNodes).induce
      (D.outwardCore b c))
    (he : (e 0).val = c)
    (hleaf : ∀ ⦃v : V⦄ (hv : InTwoBags D.bag v),
      (⟨.inl v, hv⟩ : D.coreNodes) ∈ D.outwardCore b c →
      ∀ ⦃a a' : D.coreNodes⦄, a ≠ a' →
        ((incidenceGraph D.bag).induce D.coreNodes).Adj ⟨.inl v, hv⟩ a →
        ((incidenceGraph D.bag).induce D.coreNodes).Adj ⟨.inl v, hv⟩ a' →
        ∀ j, ¬ D.IsLeafAt v j) :
    ∃ (t : V) (ht : InTwoBags D.bag t),
      (e (Fin.last n)).val = ⟨.inl t, ht⟩ ∧
      (∃ j, D.IsLeafAt t j) ∧
      ∀ v (hv : InTwoBags D.bag v) j, D.IsLeafAt v j →
        (⟨.inl v, hv⟩ : D.coreNodes) ∈ D.outwardCore b c → v = t := by
  let H := (incidenceGraph D.bag).induce D.coreNodes
  let last := (e (Fin.last n)).val
  have hnbr {a a' : D.coreNodes} (ha : H.Adj last a) (ha' : H.Adj last a') : a = a' := by
    have inside {z : D.coreNodes} (hz : z ∈ D.outwardCore b c) (hadj : H.Adj last z) :
        ((e.symm ⟨z, hz⟩).val + 1 = n) := by
      have h := e.symm.map_rel_iff.mpr (show
        (H.induce (D.outwardCore b c)).Adj (e (Fin.last n)) ⟨z, hz⟩ from hadj)
      rw [e.symm_apply_apply] at h
      rcases pathGraph_adj.mp h with h | h
      · have hh := (e.symm ⟨z, hz⟩).isLt
        change n + 1 = (e.symm ⟨z, hz⟩).val at h
        omega
      · exact h
    have outside (hl : last = c) : n = 0 := by
      have hh : e (Fin.last n) = e 0 := Subtype.ext (hl.trans he.symm)
      exact congrArg Fin.val (e.injective hh)
    rcases D.outwardCore_neighbor (e (Fin.last n)).property ha with hz | ⟨hl, rfl⟩ <;>
      rcases D.outwardCore_neighbor (e (Fin.last n)).property ha' with hz' | ⟨hl', rfl⟩
    · have hh := inside hz ha
      have hh' := inside hz' ha'
      have harg : e.symm ⟨a, hz⟩ = e.symm ⟨a', hz'⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (e.symm.injective harg)
    · have hh := inside hz ha
      have hh' := outside hl'
      omega
    · have hh := inside hz' ha'
      have hh' := outside hl
      omega
    · rfl
  have hterminal : ∃ (t : V) (ht : InTwoBags D.bag t), last = ⟨.inl t, ht⟩ := by
    rcases hl : last with ⟨t | j, h⟩
    · exact ⟨t, h, rfl⟩
    · obtain ⟨v, w, hvw, hv, hw, hvc, hwc⟩ := h
      have heq := hnbr (a := ⟨.inl v, hvc⟩) (a' := ⟨.inl w, hwc⟩)
        (hl.symm ▸ hv) (hl.symm ▸ hw)
      exact (hvw (Sum.inl.inj (congrArg Subtype.val heq))).elim
  obtain ⟨t, ht, hlast⟩ := hterminal
  have hsome : ∃ j, D.IsLeafAt t j := by
    obtain ⟨j, k, hjk, hj, hk⟩ := ht
    by_cases hji : D.IsInnerBlock j
    · refine ⟨k, hk, fun hki => hjk ?_⟩
      exact Sum.inr.inj (congrArg Subtype.val
        (hnbr (a := ⟨.inr j, hji⟩) (a' := ⟨.inr k, hki⟩)
          (hlast.symm ▸ hj) (hlast.symm ▸ hk)))
    · exact ⟨j, hj, hji⟩
  refine ⟨t, ht, hlast, hsome, fun v hv j hj hmem => ?_⟩
  let k : Fin (n + 1) := e.symm ⟨⟨.inl v, hv⟩, hmem⟩
  have hk : (e k).val = ⟨.inl v, hv⟩ := congrArg Subtype.val (e.apply_symm_apply _)
  by_cases hk' : k = Fin.last n
  · have heq : (e k).val = (⟨.inl t, ht⟩ : D.coreNodes) := by
      rw [hk']
      exact hlast
    exact Sum.inl.inj (congrArg Subtype.val (hk.symm.trans heq))
  have hkn : k.val < n := lt_of_le_of_ne (by omega) (fun h => hk' (Fin.ext h))
  let s : Fin (n + 1) := ⟨k.val + 1, by omega⟩
  have hs : H.Adj ⟨.inl v, hv⟩ (e s).val := by
    rw [← hk]
    exact e.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
  by_cases hzero : k.val = 0
  · have hc : (⟨.inl v, hv⟩ : D.coreNodes) = c := hk.symm.trans ((Fin.ext hzero : k = 0) ▸ he)
    have hb : H.Adj ⟨.inl v, hv⟩ b := hc.symm ▸ hbc.symm
    have hne : b ≠ (e s).val := by
      intro hab
      exact D.parent_not_mem_outwardCore hT hbc
        ((congrArg (fun z => z ∈ D.outwardCore b c) hab).mpr (e s).property)
    exact (hleaf hv hmem hne hb hs j hj).elim
  · let p : Fin (n + 1) := ⟨k.val - 1, by omega⟩
    have hp : H.Adj ⟨.inl v, hv⟩ (e p).val := by
      rw [← hk]
      exact e.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inr (by
        change k.val - 1 + 1 = k.val
        omega)))
    have hps : (e p).val ≠ (e s).val := by
      intro h
      have hval : p.val = s.val := congrArg Fin.val (e.injective (Subtype.ext h))
      change k.val - 1 = k.val + 1 at hval
      omega
    exact (hleaf hv hmem hps hp hs j hj).elim

/-- Cut vertices in the projection, including the entry cut. -/
def sectorCuts (x : V) (i : D.Index) (a : V ⊕ D.Index) : Set V :=
  D.sectorVertices x i a ∩ {v | InTwoBags D.bag v}

/-- The outer separation uses actual induced subgraphs, with the ordered
side selected by the endpoint from which it is reached. -/
theorem sectorVertices_onePoint [Finite V] (hG : G.Connected)
    (hx : InTwoBags D.bag x) (hxi : x ∈ D.bag i)
    (a : V ⊕ D.Index) (ha : a = .inl x ∨ a = .inr i) :
    ∃ (S : Set V) (p : OnePoint S (D.sectorVertices x i a) V),
      (∀ v, p.left v = v.val) ∧ (∀ v, p.right v = v.val) ∧
      p.right p.b = x ∧ G = p.graph (G.induce S) (G.induce (D.sectorVertices x i a)) ∧
      ∀ ⦃v w⦄, v ∈ S \ D.sectorVertices x i a →
        w ∈ D.sectorVertices x i a \ S → ¬ G.Adj v w := by
  let q := D.edgeSeparation hG hxi ((D.cut_iff x).mpr hx)
  rcases ha with rfl | rfl
  · rw [D.sectorVertices_cut_eq_vertexSide]
    exact ⟨D.blockSide x i, q.onePoint.swap, q.right_apply, q.left_apply, q.root,
      q.graph_eq.trans (q.onePoint.swap_graph _ _).symm,
      fun {_ _} hv hw he => q.no_cross hw hv he.symm⟩
  · exact ⟨D.vertexSide x i, q.onePoint, q.left_apply, q.right_apply,
      q.onePoint.root_eq.symm.trans q.root, q.graph_eq, q.no_cross⟩

private def inducedSectorOnePoint {A B S : Set V} {t : V}
    (hA : A ⊆ S) (hB : B ⊆ S) (htA : t ∈ A) (htB : t ∈ B)
    (hcover : ∀ v ∈ S, v ∈ A ∨ v ∈ B)
    (hoverlap : ∀ ⦃v⦄, v ∈ A → v ∈ B → v = t) : OnePoint A B S where
  left := ⟨Set.inclusion hA, Set.inclusion_injective _⟩
  right := ⟨Set.inclusion hB, Set.inclusion_injective _⟩
  a := ⟨t, htA⟩
  b := ⟨t, htB⟩
  identify a b := by
    constructor
    · intro h
      have he : a.val = b.val := congrArg Subtype.val h
      have hat := hoverlap a.property (he.symm ▸ b.property)
      exact ⟨Subtype.ext hat, Subtype.ext (he.symm.trans hat)⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  cover v := (hcover v.val v.property).imp
    (fun h => ⟨⟨v.val, h⟩, rfl⟩) (fun h => ⟨⟨v.val, h⟩, rfl⟩)

private theorem inducedSectorOnePoint_graph {A B S : Set V} {t : V}
    (hA : A ⊆ S) (hB : B ⊆ S) (htA : t ∈ A) (htB : t ∈ B)
    (hcover : ∀ v ∈ S, v ∈ A ∨ v ∈ B)
    (hoverlap : ∀ ⦃v⦄, v ∈ A → v ∈ B → v = t)
    (hedge : ∀ ⦃v w⦄, v ∈ S → w ∈ S → G.Adj v w →
      (v ∈ A ∧ w ∈ A) ∨ (v ∈ B ∧ w ∈ B)) :
    G.induce S = (inducedSectorOnePoint hA hB htA htB hcover hoverlap).graph
      (G.induce A) (G.induce B) := by
  ext v w
  rw [OnePoint.graph, sup_adj, map_adj, map_adj]
  constructor
  · intro h
    rcases hedge v.property w.property h with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · exact Or.inl ⟨⟨v.val, hv⟩, ⟨w.val, hw⟩, h, rfl, rfl⟩
    · exact Or.inr ⟨⟨v.val, hv⟩, ⟨w.val, hw⟩, h, rfl, rfl⟩
  · rintro (⟨v', w', h, rfl, rfl⟩ | ⟨v', w', h, rfl, rfl⟩) <;> exact h

/-- The projected sector is the graph on its cut vertices with the terminal
flower glued at their only common vertex. -/
theorem sectorVertices_spine_onePoint [Finite V] (hG : G.Connected)
    {a : V ⊕ D.Index} {t : V} (hx : InTwoBags D.bag x)
    (hi : D.IsInnerBlock i) (ht : InTwoBags D.bag t)
    (ht' : (D.deleteIncidenceEdge x i).Reachable a (.inl t))
    (hinner : ∀ j, (D.deleteIncidenceEdge x i).Reachable a (.inr j) →
      D.IsInnerBlock j → ∀ v ∈ D.bag j, InTwoBags D.bag v)
    (hleaf : ∀ v j, InTwoBags D.bag v → D.IsLeafAt v j →
      (D.deleteIncidenceEdge x i).Reachable a (.inl v) → v = t) :
    ∃ p : OnePoint (D.sectorCuts x i a) (D.flower t) (D.sectorVertices x i a),
      (∀ v, (p.left v).val = v.val) ∧ (∀ v, (p.right v).val = v.val) ∧
      (p.right p.b).val = t ∧
      G.induce (D.sectorVertices x i a) =
        p.graph (G.induce (D.sectorCuts x i a)) (G.induce (D.flower t)) := by
  let A := D.sectorCuts x i a
  let B := D.flower t
  let S := D.sectorVertices x i a
  have hS : S = insert x ({v | InTwoBags D.bag v ∧
      (D.deleteIncidenceEdge x i).Reachable a (.inl v)} ∪ B) :=
    D.sectorVertices_eq_cuts_union_flower hG hx hi ht ht' hinner hleaf
  have hA : A ⊆ S := fun _ hv => hv.1
  have hB : B ⊆ S := fun v hv => hS.symm ▸ Set.mem_insert_of_mem x (Or.inr hv)
  have htB : t ∈ B := Set.mem_insert _ _
  have htA : t ∈ A := ⟨hB htB, ht⟩
  have hoverlap {v : V} (hv : v ∈ A) (hvB : v ∈ B) : v = t := by
    rcases Set.mem_insert_iff.mp hvB with h | ⟨j, hj, hvj⟩
    · exact h
    · by_contra hne
      exact hj.not_cut_other ht hvj hne hv.2
  have hcover (v : V) (hv : v ∈ S) : v ∈ A ∨ v ∈ B := by
    rcases Set.mem_insert_iff.mp (hS ▸ hv) with h | ⟨hcut, _⟩ | h
    · exact Or.inl ⟨hv, h.symm ▸ hx⟩
    · exact Or.inl ⟨hv, hcut⟩
    · exact Or.inr h
  have hedge {v w : V} (hv : v ∈ S) (hw : w ∈ S) (ha : G.Adj v w) :
      (v ∈ A ∧ w ∈ A) ∨ (v ∈ B ∧ w ∈ B) := by
    by_cases hvA : v ∈ A
    · by_cases hwA : w ∈ A
      · exact Or.inl ⟨hvA, hwA⟩
      · have hwB := (hcover w hw).resolve_left hwA
        exact Or.inr ⟨D.flower_adj_mem ht hwB (fun h => hwA (h.symm ▸ htA)) ha.symm, hwB⟩
    · have hvB := (hcover v hv).resolve_left hvA
      exact Or.inr ⟨hvB, D.flower_adj_mem ht hvB (fun h => hvA (h.symm ▸ htA)) ha⟩
  exact ⟨inducedSectorOnePoint hA hB htA htB hcover (fun {_} => hoverlap),
    fun _ => rfl, fun _ => rfl, rfl,
    inducedSectorOnePoint_graph hA hB htA htB hcover (fun {_} => hoverlap) (fun {_ _} => hedge)⟩

private theorem outwardCore_mem_iff
    (hx : InTwoBags D.bag x) (hi : D.IsInnerBlock i) (hxi : x ∈ D.bag i)
    {b c : D.coreNodes}
    (hends : (b.val = .inl x ∧ c.val = .inr i) ∨ (b.val = .inr i ∧ c.val = .inl x))
    (z : D.coreNodes) :
    z ∈ D.outwardCore b c ↔ (D.deleteIncidenceEdge x i).Reachable c.val z.val := by
  rcases hends with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · have hb' : b = (⟨.inl x, hx⟩ : D.coreNodes) := Subtype.ext hb
    have hc' : c = (⟨.inr i, hi⟩ : D.coreNodes) := Subtype.ext hc
    subst b c
    exact D.core_delete_reachable_iff hx hi hxi _ _
  · have hb' : b = (⟨.inr i, hi⟩ : D.coreNodes) := Subtype.ext hb
    have hc' : c = (⟨.inl x, hx⟩ : D.coreNodes) := Subtype.ext hc
    subst b c
    unfold outwardCore
    rw [Sym2.eq_swap (a := (⟨.inr i, hi⟩ : D.coreNodes))]
    exact D.core_delete_reachable_iff hx hi hxi _ _

private def prependCore {b c : D.coreNodes} {n : ℕ}
    (hT : ((incidenceGraph D.bag).induce D.coreNodes).IsTree)
    (hbc : ((incidenceGraph D.bag).induce D.coreNodes).Adj b c)
    (e : pathGraph (n + 1) ≃g ((incidenceGraph D.bag).induce D.coreNodes).induce
      (D.outwardCore b c)) : Fin (n + 2) ↪ D.coreNodes where
  toFun := Fin.cases b (fun j => (e j).val)
  inj' := by
    intro j k
    refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun k => ?_) k
    · exact fun _ => rfl
    · intro h
      change b = (e k).val at h
      exact (D.parent_not_mem_outwardCore hT hbc
        ((congrArg (fun z => z ∈ D.outwardCore b c) h).mpr (e k).property)).elim
    · intro h
      change (e j).val = b at h
      exact (D.parent_not_mem_outwardCore hT hbc
        ((congrArg (fun z => z ∈ D.outwardCore b c) h).mp (e j).property)).elim
    · exact fun h => congrArg Fin.succ (e.injective (Subtype.ext h))

private theorem prependCore_adj_iff {b c : D.coreNodes} {n : ℕ}
    (hT : ((incidenceGraph D.bag).induce D.coreNodes).IsTree)
    (hbc : ((incidenceGraph D.bag).induce D.coreNodes).Adj b c)
    (e : pathGraph (n + 1) ≃g ((incidenceGraph D.bag).induce D.coreNodes).induce
      (D.outwardCore b c)) (he : (e 0).val = c) (j k : Fin (n + 2)) :
    ((incidenceGraph D.bag).induce D.coreNodes).Adj
      (D.prependCore hT hbc e j) (D.prependCore hT hbc e k) ↔ (pathGraph (n + 2)).Adj j k := by
  let H := (incidenceGraph D.bag).induce D.coreNodes
  have entry (l : Fin (n + 1)) : H.Adj b (e l).val ↔ l = 0 := by
    constructor
    · intro ha
      rcases D.outwardCore_neighbor (e l).property ha.symm with hb | ⟨hl, _⟩
      · exact (D.parent_not_mem_outwardCore hT hbc hb).elim
      · exact e.injective (Subtype.ext (hl.trans he.symm))
    · rintro rfl
      exact he.symm ▸ hbc
  refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun k => ?_) k
  · change H.Adj b b ↔ (pathGraph (n + 2)).Adj 0 0
    exact iff_of_false (fun h => h.ne rfl) (fun h => h.ne rfl)
  · change H.Adj b (e k).val ↔ (pathGraph (n + 2)).Adj 0 k.succ
    rw [entry k, pathGraph_adj, Fin.ext_iff]
    change k.val = 0 ↔ 0 + 1 = k.val + 1 ∨ k.val + 1 + 1 = 0
    omega
  · change H.Adj (e j).val b ↔ (pathGraph (n + 2)).Adj j.succ 0
    rw [adj_comm (G := H), entry j, pathGraph_adj, Fin.ext_iff]
    change j.val = 0 ↔ j.val + 1 + 1 = 0 ∨ 0 + 1 = j.val + 1
    omega
  · change (H.induce (D.outwardCore b c)).Adj (e j) (e k) ↔
      (pathGraph (n + 2)).Adj j.succ k.succ
    rw [e.map_rel_iff, pathGraph_adj, pathGraph_adj]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]

private def nodeParity (z : V ⊕ D.Index) : ℕ :=
  z.elim (fun _ => 0) (fun _ => 1)

private theorem path_nodeParity {n : ℕ} (q : Fin (n + 1) → V ⊕ D.Index)
    (h : ∀ j (hj : j + 1 < n + 1),
      (incidenceGraph D.bag).Adj (q ⟨j, by omega⟩) (q ⟨j + 1, hj⟩)) (j : Fin (n + 1)) :
    D.nodeParity (q j) = (D.nodeParity (q 0) + j.val) % 2 := by
  have step {u v : V ⊕ D.Index} (h : (incidenceGraph D.bag).Adj u v) :
      D.nodeParity v = 1 - D.nodeParity u := by
    rcases u with u | u <;> rcases v with v | v <;> first | rfl | exact h.elim
  have hbase : D.nodeParity (q 0) < 2 := by
    cases q 0 <;> simp [nodeParity]
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => exact (Nat.mod_eq_of_lt hbase).symm
  | succ j ih =>
    have hh := step (h j hj)
    rw [ih (by omega)] at hh
    change D.nodeParity (q ⟨j + 1, hj⟩) = 1 - (D.nodeParity (q 0) + j) % 2 at hh
    change D.nodeParity (q ⟨j + 1, hj⟩) = (D.nodeParity (q 0) + (j + 1)) % 2
    omega

/-- Contract the two-vertex blocks on an outward core path and glue its
terminal flower onto the resulting path of actual cuts. Both orientations
of the deleted incidence edge are allowed. -/
theorem outwardCore_project [Finite V] (hG : G.Connected)
    (hx : InTwoBags D.bag x) (hi : D.IsInnerBlock i) (hxi : x ∈ D.bag i)
    {b c : D.coreNodes} {n : ℕ}
    (hends : (b.val = .inl x ∧ c.val = .inr i) ∨ (b.val = .inr i ∧ c.val = .inl x))
    (e : pathGraph (n + 1) ≃g ((incidenceGraph D.bag).induce D.coreNodes).induce
      (D.outwardCore b c)) (he : (e 0).val = c)
    (hbridges : ∀ j (hj : D.IsInnerBlock j),
      (⟨.inr j, hj⟩ : D.coreNodes) ∈ D.outwardCore b c →
      ∃ v w, InTwoBags D.bag v ∧ InTwoBags D.bag w ∧ D.bag j = {v, w} ∧ G.Adj v w)
    (hleaf : ∀ ⦃v : V⦄ (hv : InTwoBags D.bag v),
      (⟨.inl v, hv⟩ : D.coreNodes) ∈ D.outwardCore b c →
      ∀ ⦃a a' : D.coreNodes⦄, a ≠ a' →
        ((incidenceGraph D.bag).induce D.coreNodes).Adj ⟨.inl v, hv⟩ a →
        ((incidenceGraph D.bag).induce D.coreNodes).Adj ⟨.inl v, hv⟩ a' →
        ∀ j, ¬ D.IsLeafAt v j) :
    ∃ (t : V) (m : ℕ)
      (f : pathGraph (m + 1) ≃g G.induce (D.sectorCuts x i c.val))
      (p : OnePoint (D.sectorCuts x i c.val) (D.flower t) (D.sectorVertices x i c.val)),
      (f 0).val = x ∧ f (Fin.last m) = p.a ∧ (p.right p.b).val = t ∧
      (e (Fin.last n)).val.val = .inl t ∧ (∃ j, D.IsLeafAt t j) ∧
      (∀ v, (p.left v).val = v.val) ∧ (∀ v, (p.right v).val = v.val) ∧
      G.induce (D.sectorVertices x i c.val) =
        p.graph (G.induce (D.sectorCuts x i c.val)) (G.induce (D.flower t)) := by
  classical
  let H := (incidenceGraph D.bag).induce D.coreNodes
  let A := D.sectorCuts x i c.val
  have hT := D.core_isTree hx
  have hbc : H.Adj b c := by
    change (incidenceGraph D.bag).Adj b.val c.val
    rcases hends with ⟨hb, hc⟩ | ⟨hb, hc⟩ <;> rw [hb, hc] <;> exact hxi
  have hreach := D.outwardCore_mem_iff hx hi hxi hends
  obtain ⟨t, ht, hlast, htf, hl⟩ := D.outwardCore_terminal hT hbc e he hleaf
  have htmem : (⟨.inl t, ht⟩ : D.coreNodes) ∈ D.outwardCore b c := hlast ▸ (e (Fin.last n)).property
  have hl' (v : V) (j : D.Index) (hv : InTwoBags D.bag v) (hj : D.IsLeafAt v j)
      (hr : (D.deleteIncidenceEdge x i).Reachable c.val (.inl v)) : v = t :=
    hl v hv j hj ((hreach ⟨.inl v, hv⟩).mpr hr)
  have pair (j : D.Index) (hj : (D.deleteIncidenceEdge x i).Reachable c.val (.inr j))
      (hji : D.IsInnerBlock j) :
      ∃ v w, InTwoBags D.bag v ∧ InTwoBags D.bag w ∧ D.bag j = {v, w} ∧ G.Adj v w :=
    hbridges j hji ((hreach ⟨.inr j, hji⟩).mpr hj)
  have hbcut (j : D.Index) (hj : (D.deleteIncidenceEdge x i).Reachable c.val (.inr j))
      (hji : D.IsInnerBlock j) (v : V) (hv : v ∈ D.bag j) : InTwoBags D.bag v := by
    obtain ⟨a, a', ha, ha', hb, _⟩ := pair j hj hji
    rw [hb, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    exact hv.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ ha')
  have hbadj (j : D.Index) (hj : (D.deleteIncidenceEdge x i).Reachable c.val (.inr j))
      (hji : D.IsInnerBlock j) (v w : V) (hv : v ∈ D.bag j) (hw : w ∈ D.bag j) (hne : v ≠ w) :
      G.Adj v w := by
    obtain ⟨a, a', _, _, hb, ha⟩ := pair j hj hji
    rw [hb, Set.mem_insert_iff, Set.mem_singleton_iff] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact (hne rfl).elim
    · exact ha
    · exact ha.symm
    · exact (hne rfl).elim
  obtain ⟨p, hpl, hpr, hpt, hp⟩ :=
    D.sectorVertices_spine_onePoint hG hx hi ht ((hreach _).mp htmem) hbcut hl'
  let q := D.prependCore hT hbc e
  have hq (j k : Fin (n + 2)) : H.Adj (q j) (q k) ↔ (pathGraph (n + 2)).Adj j k :=
    D.prependCore_adj_iff hT hbc e he j k
  have hqend : (q (Fin.last (n + 1))).val = .inl t :=
    congrArg Subtype.val hlast
  let phase := D.nodeParity (q 0).val
  have hphase : phase < 2 := by
    change D.nodeParity b.val < 2
    rcases hends with ⟨hb, _⟩ | ⟨hb, _⟩ <;> simp [hb, nodeParity]
  have parity (j : Fin (n + 2)) : D.nodeParity (q j).val = (phase + j.val) % 2 :=
    D.path_nodeParity (fun j => (q j).val)
      (fun _ _ => (hq _ _).mpr (pathGraph_adj.mpr (Or.inl rfl))) j
  have hendParity : (n + 1) % 2 = phase := by
    have hh := parity (Fin.last (n + 1))
    rw [hqend] at hh
    change 0 = (phase + (n + 1)) % 2 at hh
    omega
  have locate (v : V) : v ∈ A ↔ ∃ j, (q j).val = .inl v := by
    constructor
    · rintro ⟨hv, hcut⟩
      rcases Set.mem_insert_iff.mp hv with rfl | hr
      · rcases hends with ⟨hb, hc⟩ | ⟨hb, hc⟩
        · exact ⟨0, hb⟩
        · exact ⟨(0 : Fin (n + 1)).succ, (congrArg Subtype.val he).trans hc⟩
      · let z : D.outwardCore b c := ⟨⟨.inl v, hcut⟩, (hreach _).mpr hr⟩
        refine ⟨(e.symm z).succ, ?_⟩
        change (e (e.symm z)).val.val = .inl v
        rw [e.apply_symm_apply]
    · rintro ⟨j, hj⟩
      have hv : InTwoBags D.bag v := by
        have hh := (q j).property
        rw [hj] at hh
        exact hh
      refine ⟨?_, hv⟩
      revert hj
      refine Fin.cases ?_ (fun k => ?_) j
      · intro hj
        change b.val = .inl v at hj
        rcases hends with ⟨hb, _⟩ | ⟨hb, _⟩
        · exact Set.mem_insert_iff.mpr (Or.inl (Sum.inl.inj (hj.symm.trans hb)))
        · exact (Sum.inr_ne_inl (hb.symm.trans hj)).elim
      · intro hj
        have hh := (hreach (e k).val).mp (e k).property
        change (e k).val.val = .inl v at hj
        rw [hj] at hh
        exact Set.mem_insert_iff.mpr (Or.inr hh)
  let m := (n + 1) / 2
  let ix (k : Fin (m + 1)) : Fin (n + 2) :=
    ⟨2 * k.val + phase, by have hk := k.isLt; dsimp [m] at hk; omega⟩
  have atCut (k : Fin (m + 1)) : ∃ v, (q (ix k)).val = .inl v := by
    have hh := parity (ix k)
    have hzero : D.nodeParity (q (ix k)).val = 0 := by
      change _ = (phase + (2 * k.val + phase)) % 2 at hh
      omega
    rcases h : (q (ix k)).val with v | j
    · exact ⟨v, rfl⟩
    · rw [h] at hzero
      exact (show (1 : ℕ) ≠ 0 by decide) hzero |>.elim
  let f (k : Fin (m + 1)) : A :=
    ⟨(atCut k).choose, (locate _).mpr ⟨ix k, (atCut k).choose_spec⟩⟩
  have hf (k : Fin (m + 1)) : (q (ix k)).val = .inl (f k).val := (atCut k).choose_spec
  have hinj : Function.Injective f := by
    intro j k hj
    have heq := congrArg Fin.val (q.injective (Subtype.ext
      ((hf j).trans ((congrArg (fun v : A => Sum.inl v.val) hj).trans (hf k).symm))))
    change 2 * j.val + phase = 2 * k.val + phase at heq
    exact Fin.ext (by omega)
  have hsurj : Function.Surjective f := by
    intro v
    obtain ⟨j, hj⟩ := (locate v.val).mp v.property
    have hh := parity j
    rw [hj] at hh
    change 0 = (phase + j.val) % 2 at hh
    let k : Fin (m + 1) := ⟨j.val / 2, by have := j.isLt; dsimp [m]; omega⟩
    have heq : ix k = j := Fin.ext (by change 2 * (j.val / 2) + phase = j.val; omega)
    exact ⟨k, Subtype.ext (Sum.inl.inj ((hf k).symm.trans (heq.symm ▸ hj)))⟩
  have hfadj (k l : Fin (m + 1)) :
      G.Adj (f k).val (f l).val ↔ (pathGraph (m + 1)).Adj k l := by
    have incidence j (hj : D.IsInnerBlock j)
        (hr : (D.deleteIncidenceEdge x i).Reachable c.val (.inr j)) :
        ∃ r : Fin (n + 2), (q r).val = .inr j := by
      let z : D.outwardCore b c := ⟨⟨.inr j, hj⟩, (hreach _).mpr hr⟩
      refine ⟨(e.symm z).succ, ?_⟩
      change (e (e.symm z)).val.val = .inr j
      rw [e.apply_symm_apply]
    have step (k l : Fin (m + 1)) (hkl : k.val + 1 = l.val) :
        G.Adj (f k).val (f l).val := by
      let r : Fin (n + 1) := ⟨(ix k).val, by
        have hh := (ix l).isLt
        change 2 * l.val + phase < n + 2 at hh
        change 2 * k.val + phase < n + 1
        omega⟩
      have hkr : H.Adj (q (ix k)) (q r.succ) :=
        (hq _ _).mpr (pathGraph_adj.mpr (Or.inl rfl))
      have hrl : H.Adj (q r.succ) (q (ix l)) :=
        (hq _ _).mpr (pathGraph_adj.mpr (Or.inl (by
          change 2 * k.val + phase + 1 + 1 = 2 * l.val + phase
          omega)))
      change (incidenceGraph D.bag).Adj (q (ix k)).val (q r.succ).val at hkr
      change (incidenceGraph D.bag).Adj (q r.succ).val (q (ix l)).val at hrl
      rw [hf k] at hkr
      rw [hf l] at hrl
      rcases hrj : (q r.succ).val with v | j
      · rw [hrj] at hkr
        exact hkr.elim
      · have hj := (q r.succ).property
        rw [hrj] at hj hkr hrl
        change (e r).val.val = .inr j at hrj
        have hr := (hreach (e r).val).mp (e r).property
        exact hbadj j (hrj ▸ hr) hj _ _ hkr hrl (fun heq =>
          (show k ≠ l from fun h => by
            have hv := congrArg Fin.val h
            omega) (hinj (Subtype.ext heq)))
    constructor
    · intro ha
      rcases (D.sector_adj_iff hx hi (f k).property.1 (f l).property.1 hbadj hl').mp ha with
        ⟨_, hk, hl⟩ | ⟨hne, j, hr, hj, hkj, hlj⟩
      · have ht' (v : A) (hv : v.val ∈ D.flower t) : (p.right ⟨v.val, hv⟩).val = v.val :=
          hpr _
        have isRoot (v : A) (hv : v.val ∈ D.flower t) : v = p.a :=
          ((p.identify v ⟨v.val, hv⟩).mp (Subtype.ext ((hpl v).trans (ht' v hv).symm))).1
        exact (ha.ne (congrArg Subtype.val ((isRoot (f k) hk).trans (isRoot (f l) hl).symm))).elim
      · obtain ⟨r, hr'⟩ := incidence j hj hr
        have near (k : Fin (m + 1)) (hk : (f k).val ∈ D.bag j) :=
          pathGraph_adj.mp ((hq (ix k) r).mp (by
            change (incidenceGraph D.bag).Adj (q (ix k)).val (q r).val
            rw [hf k, hr']
            exact hk))
        have hkl : k.val ≠ l.val := fun h => hne (congrArg Subtype.val (congrArg f (Fin.ext h)))
        apply pathGraph_adj.mpr
        have hk := near k hkj
        have hl := near l hlj
        change 2 * k.val + phase + 1 = r.val ∨ r.val + 1 = 2 * k.val + phase at hk
        change 2 * l.val + phase + 1 = r.val ∨ r.val + 1 = 2 * l.val + phase at hl
        omega
    · intro ha
      exact (pathGraph_adj.mp ha).elim (step k l) (fun h => (step l k h).symm)
  let fIso : pathGraph (m + 1) ≃g G.induce A :=
    { toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩
      map_rel_iff' := fun {k l} => hfadj k l }
  have entry : (q (ix 0)).val = .inl x := by
    rcases hends with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · have hz : phase = 0 := by change D.nodeParity b.val = 0; rw [hb]; rfl
      rw [show ix 0 = 0 from Fin.ext (by simpa [ix] using hz)]
      exact hb
    · have ho : phase = 1 := by change D.nodeParity b.val = 1; rw [hb]; rfl
      rw [show ix 0 = (0 : Fin (n + 1)).succ from Fin.ext (by simpa [ix] using ho)]
      exact (congrArg Subtype.val he).trans hc
  have lastIx : ix (Fin.last m) = Fin.last (n + 1) :=
    Fin.ext (by change 2 * ((n + 1) / 2) + phase = n + 1; omega)
  have lastVal : (f (Fin.last m)).val = t := Sum.inl.inj ((hf _).symm.trans (lastIx.symm ▸ hqend))
  have pa : p.a.val = t := by
    have hh := congrArg Subtype.val p.root_eq
    rw [hpl, hpt] at hh
    exact hh
  exact ⟨t, m, fIso, p, Sum.inl.inj ((hf 0).symm.trans entry),
    Subtype.ext (lastVal.trans pa.symm), hpt, congrArg Subtype.val hlast, htf, hpl, hpr, hp⟩

/-- The outward original-graph side of one incident block is on the
retained side of the cut from a different incident block. -/
theorem blockSide_subset_vertexSide {j : D.Index}
    (hxi : x ∈ D.bag i) (hxj : x ∈ D.bag j) (hij : i ≠ j) :
    D.blockSide x j ⊆ D.vertexSide x i := by
  let T := incidenceGraph D.bag
  have ei : T.Adj (.inl x) (.inr i) := hxi
  have ej : T.Adj (.inl x) (.inr j) := hxj
  have bi := isAcyclic_iff_forall_adj_isBridge.mp D.isTree.isAcyclic ei
  have bj := isAcyclic_iff_forall_adj_isBridge.mp D.isTree.isAcyclic ej
  have hs := BridgeSplit.ofBridge_compl_subset_side D.isTree.connected ei bi ej bj
    (fun h => hij (Sum.inr.inj h.symm))
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl | hr
  · exact Reachable.rfl
  · exact hs ((Set.ext_iff.mp (BridgeSplit.ofBridge_compl_eq D.isTree.connected ej bj) _).mpr hr)

/-- A branch at one vertex of a block lies on the block side of the edge
at any other vertex, excluding the other vertex itself. -/
theorem vertexSide_subset_blockSide_diff {y : V}
    (hxi : x ∈ D.bag i) (hyi : y ∈ D.bag i) (hxy : x ≠ y) :
    D.vertexSide y i ⊆ D.blockSide x i \ {x} := by
  let T := incidenceGraph D.bag
  have ex : T.Adj (.inr i) (.inl x) := hxi
  have ey : T.Adj (.inr i) (.inl y) := hyi
  have bx := isAcyclic_iff_forall_adj_isBridge.mp D.isTree.isAcyclic ex
  have by' := isAcyclic_iff_forall_adj_isBridge.mp D.isTree.isAcyclic ey
  have hs := BridgeSplit.ofBridge_compl_subset_side D.isTree.connected ex bx ey by'
    (fun h => hxy (Sum.inl.inj h.symm))
  intro v hv
  have hv' : Sum.inl v ∈ (BridgeSplit.ofBridge ey by').sideᶜ := by
    rw [BridgeSplit.ofBridge_compl_eq D.isTree.connected ey by']
    change (T.deleteEdges {s(Sum.inr i, Sum.inl y)}).Reachable (.inl y) (.inl v)
    rw [Sym2.eq_swap]
    exact hv
  have hv'' := hs hv'
  change (T.deleteEdges {s(Sum.inr i, Sum.inl x)}).Reachable (.inr i) (.inl v) at hv''
  refine ⟨Set.mem_insert_of_mem _ ?_, fun he => ?_⟩
  · rw [Sym2.eq_swap] at hv''
    exact hv''
  · obtain rfl := Set.mem_singleton_iff.mp he
    exact (BridgeSplit.ofBridge ex bx).target hv''

/-- The block side of an incidence edge is the central bag together with
the branches at its other cut vertices. -/
theorem blockSide_eq_bag_union_vertexSides [Finite V]
    (hG : G.Connected) (hx : InTwoBags D.bag x) (hxi : x ∈ D.bag i) :
    D.blockSide x i = D.bag i ∪
      {v | ∃ y ∈ D.bag i, InTwoBags D.bag y ∧ y ≠ x ∧ v ∈ D.vertexSide y i} := by
  let T := incidenceGraph D.bag
  let p := D.edgeSeparation hG hxi ((D.cut_iff x).mpr hx)
  have branches {z : V ⊕ D.Index} (hz : T.Reachable (.inr i) z) :
      z = .inr i ∨ ∃ y ∈ D.bag i, (D.deleteIncidenceEdge y i).Reachable (.inl y) z := by
    have hw := (reachable_iff_reflTransGen _ _).mp hz
    clear hz
    induction hw with
    | refl => exact Or.inl rfl
    | @tail a b _ hab ih =>
      rcases ih with rfl | ⟨y, hy, hr⟩
      · rcases b with v | j
        · exact Or.inr ⟨v, hab, Reachable.rfl⟩
        · exact hab.elim
      · by_cases he : s(a, b) = s(Sum.inl y, Sum.inr i)
        · rcases Sym2.eq_iff.mp he with ⟨_, hb⟩ | ⟨ha, _⟩
          · exact Or.inl hb
          · have hiy : T.Adj (.inl y) (.inr i) := hy
            have hb := isAcyclic_iff_forall_adj_isBridge.mp D.isTree.isAcyclic hiy
            rw [ha] at hr
            exact ((isBridge_iff.mp hb) hr).elim
        · exact Or.inr ⟨y, hy, hr.trans (deleteEdges_adj.mpr ⟨hab, he⟩).reachable⟩
  refine Set.Subset.antisymm ?_ ?_
  · intro v hv
    by_cases hvi : v ∈ D.bag i
    · exact Or.inl hvi
    obtain ⟨y, hy, hr⟩ := (branches (D.isTree.connected (.inr i) (.inl v))).resolve_left
      Sum.inl_ne_inr
    have hyx : y ≠ x := by
      intro he
      subst y
      have he := p.overlap ▸ (show v ∈ D.vertexSide x i ∩ D.blockSide x i from ⟨hr, hv⟩)
      exact hvi (Set.mem_singleton_iff.mp he ▸ hxi)
    have hyv : y ≠ v := fun he => hvi (he ▸ hy)
    obtain ⟨z, hz⟩ := hr.nonempty_neighborSet_left (fun he => hyv (Sum.inl.inj he))
    have hd := deleteEdges_adj.mp hz
    rcases z with w | j
    · exact hd.1.elim
    · exact Or.inr ⟨y, hy, ⟨i, j, fun h => hd.2 (by simp [h]), hy, hd.1⟩, hyx, hr⟩
  · rintro v (hv | ⟨y, hy, _, hyx, hv⟩)
    · exact p.block_bag_subset Reachable.rfl hv
    · exact (D.vertexSide_subset_blockSide_diff hxi hy hyx.symm hv).1

/-- Two branches at the same cut can be removed in order. The retained
graph is induced on the intersection of the two retained sides, and
the two gluing roots have the same image at the specified cut. -/
theorem two_blockSides_onePoint [Finite V] {j : D.Index}
    (hG : G.Connected) (hx : InTwoBags D.bag x)
    (hxi : x ∈ D.bag i) (hxj : x ∈ D.bag j) (hij : i ≠ j) :
    ∃ (inner : OnePoint (↑(D.vertexSide x i ∩ D.vertexSide x j : Set V))
        (D.blockSide x i) (D.vertexSide x j))
      (outer : OnePoint (D.vertexSide x j) (D.blockSide x j) V),
      outer.a = inner.left inner.a ∧ inner.a.val = x ∧
      (∀ v, (inner.left v).val = v.val) ∧ (∀ v, (inner.right v).val = v.val) ∧
      (∀ v, outer.left v = v.val) ∧ (∀ v, outer.right v = v.val) ∧
      G = outer.graph
        (inner.graph (G.induce (D.vertexSide x i ∩ D.vertexSide x j)) (G.induce (D.blockSide x i)))
        (G.induce (D.blockSide x j)) := by
  let p := D.edgeSeparation hG hxi ((D.cut_iff x).mpr hx)
  let q := D.edgeSeparation hG hxj ((D.cut_iff x).mpr hx)
  let R := D.vertexSide x i ∩ D.vertexSide x j
  let A := D.blockSide x i
  let S := D.vertexSide x j
  have hR : R ⊆ S := fun _ hv => hv.2
  have hA : A ⊆ S := D.blockSide_subset_vertexSide hxj hxi hij.symm
  have hxR : x ∈ R := ⟨Reachable.rfl, Reachable.rfl⟩
  have hxA : x ∈ A := Set.mem_insert _ _
  have cover (v : V) (hv : v ∈ S) : v ∈ R ∨ v ∈ A := by
    have hv' : v ∈ D.vertexSide x i ∪ A := p.cover.symm ▸ Set.mem_univ v
    exact hv'.imp (fun h => ⟨h, hv⟩) id
  have overlap {v : V} (hv : v ∈ R) (hvA : v ∈ A) : v = x := by
    have he : v ∈ ({x} : Set V) := p.overlap ▸ (show v ∈ D.vertexSide x i ∩ A from ⟨hv.1, hvA⟩)
    exact Set.mem_singleton_iff.mp he
  have edges {v w : V} (hv : v ∈ S) (hw : w ∈ S) (ha : G.Adj v w) :
      (v ∈ R ∧ w ∈ R) ∨ (v ∈ A ∧ w ∈ A) := by
    by_cases hvR : v ∈ R
    · by_cases hwR : w ∈ R
      · exact Or.inl ⟨hvR, hwR⟩
      · have hwA := (cover w hw).resolve_left hwR
        have hvA : v ∈ A := by
          by_contra hn
          exact p.no_cross ⟨hvR.1, hn⟩ ⟨hwA, fun ht => hwR ⟨ht, hw⟩⟩ ha
        exact Or.inr ⟨hvA, hwA⟩
    · have hvA := (cover v hv).resolve_left hvR
      have hwA : w ∈ A := by
        by_contra hn
        exact p.no_cross ⟨((cover w hw).resolve_right hn).1, hn⟩
          ⟨hvA, fun ht => hvR ⟨ht, hv⟩⟩ ha.symm
      exact Or.inr ⟨hvA, hwA⟩
  let inner := inducedSectorOnePoint hR hA hxR hxA cover (fun {_} => overlap)
  have hinner := inducedSectorOnePoint_graph (G := G) hR hA hxR hxA cover
    (fun {_} => overlap) (fun {_ _} => edges)
  refine ⟨inner, q.onePoint, ?_, rfl, fun _ => rfl, fun _ => rfl, q.left_apply, q.right_apply, ?_⟩
  · exact Subtype.ext ((q.left_apply q.onePoint.a).symm.trans q.root)
  · rw [← hinner]
    exact q.graph_eq

end SectorProjection

end BlockIncidence

end D5.S3.Combinatorics.Graph
