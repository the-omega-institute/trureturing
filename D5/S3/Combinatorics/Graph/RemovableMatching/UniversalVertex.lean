/- GID: D5/S3/Combinatorics/Graph/RemovableMatching/UniversalVertex
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/RemovableMatching/UniversalVertex
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lake/module/D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin]
   utility: none
   digest: Exact removable-matching reduction for a universal vertex. -/

module

public import D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin
import Mathlib.Data.Finset.Preimage

/-! # Removable matchings and a universal vertex

Deleting a universal vertex lowers the matching size and the vertex-deletion
budget by one. The converse adds a spoke to a vertex left unmatched by the
interior matching, provided that vertex has enough neighbors to survive the
larger deletion budget.
-/

public section

set_option autoImplicit false

open SimpleGraph
open scoped Finset
open D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin

namespace D5.S3.Combinatorics.Graph.RemovableMatching.UniversalVertex

variable {V : Type*} {s b : ℕ}

private abbrev hub : V ⊕ PUnit := Sum.inr PUnit.unit

private abbrev liftEdge : Sym2 V → Sym2 (V ⊕ PUnit) := Sym2.map Sum.inl

private theorem liftEdge_injective : Function.Injective (liftEdge (V := V)) :=
  Sym2.map.injective Sum.inl_injective

private theorem hub_not_mem_liftEdge (e : Sym2 V) : hub ∉ liftEdge e := by
  rintro h
  obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp h
  cases hv

private theorem mem_range_liftEdge (e : Sym2 (V ⊕ PUnit)) :
    e ∈ Set.range liftEdge ↔ hub ∉ e := by
  constructor
  · rintro ⟨f, rfl⟩
    exact hub_not_mem_liftEdge f
  · refine e.inductionOn ?_
    rintro (a | ⟨⟩) (c | ⟨⟩) h
    · exact ⟨s(a, c), rfl⟩
    all_goals exact (h (by simp [Sym2.mem_iff])).elim

private theorem adj_left {H : SimpleGraph V} {v w : V} :
    (completeJoin H (⊥ : SimpleGraph PUnit)).Adj (Sum.inl v) (Sum.inl w) ↔ H.Adj v w := by
  simp [completeJoin, completeBipartiteGraph]

private theorem adj_hub {H : SimpleGraph V} {v : V} :
    (completeJoin H (⊥ : SimpleGraph PUnit)).Adj hub (Sum.inl v) := by
  simp [completeJoin, completeBipartiteGraph]

private theorem liftEdge_mem {H : SimpleGraph V} {e : Sym2 V} :
    liftEdge e ∈ (completeJoin H (⊥ : SimpleGraph PUnit)).edgeSet ↔ e ∈ H.edgeSet := by
  exact e.inductionOn fun _ _ => adj_left

/-- A cut containing the hub induces precisely the surviving interior. -/
private noncomputable def afterHubIso (H : SimpleGraph V)
    (I : Finset (Sym2 V)) (M : Finset (Sym2 (V ⊕ PUnit)))
    (hI : ∀ e, e ∈ I ↔ liftEdge e ∈ M) (D : Finset (V ⊕ PUnit)) (hD : hub ∈ D) :
    (H.deleteEdges I).induce {v | v ∉ D.toLeft} ≃g
      ((completeJoin H (⊥ : SimpleGraph PUnit)).deleteEdges M).induce {x | x ∉ D} := by
  let lift : {v : V // v ∉ D.toLeft} → {x : V ⊕ PUnit // x ∉ D} :=
    fun v => ⟨Sum.inl v.val, fun h => v.prop (Finset.mem_toLeft.mpr h)⟩
  have hBij : Function.Bijective lift := by
    constructor
    · intro v w h
      exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
    · rintro ⟨v | ⟨⟩, hv⟩
      · exact ⟨⟨v, fun h => hv (Finset.mem_toLeft.mp h)⟩, rfl⟩
      · exact (hv hD).elim
  exact
    { toEquiv := Equiv.ofBijective lift hBij
      map_rel_iff' := by
        intro v w
        change ((completeJoin H (⊥ : SimpleGraph PUnit)).deleteEdges M).Adj
          (Sum.inl v.val) (Sum.inl w.val) ↔ (H.deleteEdges I).Adj v.val w.val
        rw [deleteEdges_adj, deleteEdges_adj, adj_left]
        exact and_congr_right fun _ => (not_congr (hI s(v.val, w.val))).symm }

private noncomputable def interiorEdges (M : Finset (Sym2 (V ⊕ PUnit))) : Finset (Sym2 V) :=
  M.preimage liftEdge liftEdge_injective.injOn

/-- Restrict to the interior and restore any surplus matching edges. -/
theorem remove_universal_vertex (H : SimpleGraph V)
    {M : Finset (Sym2 (V ⊕ PUnit))}
    (hM : IsRemovableMatching (completeJoin H (⊥ : SimpleGraph PUnit)) M (s + 1) (b + 1)) :
    ∃ I : Finset (Sym2 V), IsRemovableMatching H I s b := by
  classical
  obtain ⟨hEdges, hSize, hMatch, hCuts⟩ := hM
  let I := interiorEdges M
  have hI (e : Sym2 V) : e ∈ I ↔ liftEdge e ∈ M := Finset.mem_preimage
  have hCard : #I = #(M.filter fun e => hub ∉ e) := by
    simp only [I, interiorEdges, Finset.card_preimage, mem_range_liftEdge]
  have hSpoke : #(M.filter fun e => hub ∈ e) ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    by_contra hne
    obtain ⟨heM, heU⟩ := Finset.mem_filter.mp he
    obtain ⟨hfM, hfU⟩ := Finset.mem_filter.mp hf
    exact hMatch heM hfM hne hub heU hfU
  have hSplit := Finset.card_filter_add_card_filter_not (s := M) (fun e => hub ∈ e)
  obtain ⟨J, hJI, hJCard⟩ := Finset.exists_subset_card_eq (show s ≤ #I by omega)
  refine ⟨J, ?_, hJCard, ?_, ?_⟩
  · intro e he
    exact liftEdge_mem.mp (hEdges ((hI e).mp (hJI he)))
  · intro e he f hf hne v hv hv'
    exact hMatch ((hI e).mp (hJI he)) ((hI f).mp (hJI hf))
      (fun h => hne (liftEdge_injective h)) (Sum.inl v)
      (Sym2.mem_map.mpr ⟨v, hv, rfl⟩) (Sym2.mem_map.mpr ⟨v, hv', rfl⟩)
  · intro D hD
    let C := D.disjSum ({PUnit.unit} : Finset PUnit)
    have hHub : hub ∈ C := by simp [C]
    have hC : #C ≤ b + 1 := by simpa [C, Finset.card_disjSum] using Nat.add_le_add_right hD 1
    have hConn := (afterHubIso H I M hI C hHub).connected_iff.mpr (hCuts C hC)
    have hRestore : H.deleteEdges I ≤ H.deleteEdges J := deleteEdges_anti hJI
    have hMono : (H.deleteEdges I).induce {v | v ∉ C.toLeft} ≤
        (H.deleteEdges J).induce {v | v ∉ C.toLeft} := fun _ _ h => hRestore h
    have hLeft : C.toLeft = D := Finset.toLeft_disjSum
    have hRestored := hConn.mono hMono
    rw [hLeft] at hRestored
    exact hRestored

private abbrev spoke (v : V) : Sym2 (V ⊕ PUnit) := s(hub, Sum.inl v)

private theorem spoke_ne_liftEdge (v : V) (e : Sym2 V) : spoke v ≠ liftEdge e := by
  intro h
  exact hub_not_mem_liftEdge e (h ▸ (by simp [Sym2.mem_iff] : hub ∈ spoke v))

private noncomputable def addSpoke (I : Finset (Sym2 V)) (v : V) :
    Finset (Sym2 (V ⊕ PUnit)) := by
  classical
  exact insert (spoke v) (I.image liftEdge)

/-- An unmatched vertex of degree at least b + 2 supports the extra spoke. -/
theorem add_universal_vertex [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {I : Finset (Sym2 V)} (hI : IsRemovableMatching H I s b)
    (v : V) (hFree : ∀ e ∈ I, v ∉ e) (hDegree : b + 2 ≤ H.degree v) :
    ∃ M : Finset (Sym2 (V ⊕ PUnit)),
      IsRemovableMatching (completeJoin H (⊥ : SimpleGraph PUnit)) M (s + 1) (b + 1) := by
  classical
  obtain ⟨hEdges, hSize, hMatch, hCuts⟩ := hI
  let M := addSpoke I v
  have hM (e : Sym2 (V ⊕ PUnit)) : e ∈ M ↔ e = spoke v ∨ ∃ f ∈ I, liftEdge f = e := by
    simp [M, addSpoke]
  have hInterior (e : Sym2 V) : e ∈ I ↔ liftEdge e ∈ M := by
    rw [hM]
    constructor
    · exact fun he => Or.inr ⟨e, he, rfl⟩
    · rintro (h | ⟨f, hf, h⟩)
      · exact (spoke_ne_liftEdge v e h.symm).elim
      · exact liftEdge_injective h ▸ hf
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases (hM e).mp he with rfl | ⟨f, hf, rfl⟩
    · exact (mem_edgeSet (G := completeJoin H (⊥ : SimpleGraph PUnit))).mpr adj_hub
    · exact liftEdge_mem.mpr (hEdges hf)
  · have hNot : spoke v ∉ I.image liftEdge := by
      rintro h
      obtain ⟨f, _, hf⟩ := Finset.mem_image.mp h
      exact spoke_ne_liftEdge v f hf.symm
    change #(insert (spoke v) (I.image liftEdge)) = s + 1
    rw [Finset.card_insert_of_notMem hNot, Finset.card_image_of_injective _ liftEdge_injective, hSize]
  · have hDisjoint (e : Sym2 V) (he : e ∈ I) {x : V ⊕ PUnit}
        (hx : x ∈ liftEdge e) (hy : x ∈ spoke v) : False := by
      obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.mp hx
      have h : w = v := by simpa [Sym2.mem_iff] using hy
      exact hFree e he (h ▸ hw)
    intro e he f hf hne x hx hy
    rcases (hM e).mp he with rfl | ⟨e', he', rfl⟩ <;>
      rcases (hM f).mp hf with rfl | ⟨f', hf', rfl⟩
    · exact hne rfl
    · exact hDisjoint f' hf' hy hx
    · exact hDisjoint e' he' hx hy
    · obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.mp hx
      obtain ⟨z, hz, heq⟩ := Sym2.mem_map.mp hy
      exact hMatch he' hf' (fun h => hne (congrArg liftEdge h)) w hw
        (Sum.inl.inj heq ▸ hz)
  · intro D hD
    by_cases hHub : hub ∈ D
    · have hRight : 0 < #D.toRight := Finset.card_pos.mpr ⟨PUnit.unit, Finset.mem_toRight.mpr hHub⟩
      have hSplit := D.card_toLeft_add_card_toRight
      exact (afterHubIso H I M hInterior D hHub).connected_iff.mp (hCuts D.toLeft (by omega))
    · let S : Set (V ⊕ PUnit) := {x | x ∉ D}
      let G := ((completeJoin H (⊥ : SimpleGraph PUnit)).deleteEdges M).induce S
      let u : S := ⟨hub, hHub⟩
      let left (w : V) (hw : Sum.inl w ∉ D) : S := ⟨Sum.inl w, hw⟩
      have hSpoke {w : V} {hw : Sum.inl w ∉ D} (hne : w ≠ v) : G.Adj u (left w hw) := by
        apply deleteEdges_adj.mpr
        refine ⟨adj_hub, fun he => ?_⟩
        rcases (hM (spoke w)).mp he with he | ⟨f, _, hf⟩
        · exact hne (Sum.inl.inj (Sym2.congr_right.mp he))
        · exact spoke_ne_liftEdge w f hf.symm
      change G.Connected
      apply G.connected_iff_exists_forall_reachable.mpr
      refine ⟨u, ?_⟩
      rintro ⟨w | ⟨⟩, hw⟩
      · by_cases h : w = v
        · subst w
          have hLarge : #D.toLeft < #(H.neighborFinset v) :=
            lt_of_le_of_lt D.card_toLeft_le (lt_of_le_of_lt hD hDegree)
          obtain ⟨w, hwAdj, hwOutside⟩ := Finset.exists_mem_notMem_of_card_lt_card hLarge
          have hvw : H.Adj v w := (H.mem_neighborFinset v w).mp hwAdj
          have hwD : Sum.inl w ∉ D := fun hw => hwOutside (Finset.mem_toLeft.mpr hw)
          have hEdge : G.Adj (left v hw) (left w hwD) := by
            apply deleteEdges_adj.mpr
            refine ⟨adj_left.mpr hvw, fun he => ?_⟩
            exact hFree s(v, w) ((hInterior s(v, w)).mpr he) (by simp [Sym2.mem_iff])
          exact (hSpoke (hw := hwD) hvw.ne.symm).reachable.trans hEdge.symm.reachable
        · exact (hSpoke (hw := hw) h).reachable
      · exact Reachable.rfl

/-- Universal vertex removal lowers the matching size and deletion budget by one. -/
theorem removable_matching_completeJoin_punit_iff [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hOrder : 2 * s + 1 ≤ Fintype.card V) (hDegree : ∀ v, b + 2 ≤ H.degree v) :
    (∃ M : Finset (Sym2 (V ⊕ PUnit)),
      IsRemovableMatching (completeJoin H (⊥ : SimpleGraph PUnit)) M (s + 1) (b + 1)) ↔
    (∃ I : Finset (Sym2 V), IsRemovableMatching H I s b) := by
  classical
  constructor
  · rintro ⟨M, hM⟩
    exact remove_universal_vertex H hM
  · rintro ⟨I, hI⟩
    let endpoints := I.biUnion Sym2.toFinset
    have hCount : #endpoints ≤ 2 * s := by
      have h := Finset.card_biUnion_le (s := I) (t := Sym2.toFinset)
      rw [show (∑ e ∈ I, #e.toFinset) = #I * 2 from
        Finset.sum_const_nat fun e he =>
          Sym2.card_toFinset_of_not_isDiag e (H.not_isDiag_of_mem_edgeSet (hI.1 he))] at h
      rw [hI.2.1, Nat.mul_comm] at h
      exact h
    have hOutside : #endpoints < #(Finset.univ : Finset V) := by
      rw [Finset.card_univ]
      omega
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hOutside
    exact add_universal_vertex H hI v
      (fun e he hve => hv (Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hve⟩))
      (hDegree v)

end D5.S3.Combinatorics.Graph.RemovableMatching.UniversalVertex
