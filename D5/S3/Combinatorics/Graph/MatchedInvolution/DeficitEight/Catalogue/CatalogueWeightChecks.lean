/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueWeightChecks
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueWeightChecks
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueWeightChecks.edgeCount_of_oriented
   digest: Checked connected representatives and their weights form the catalogue for edge deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueDegreeChecks

namespace AndresRezan.ConnectedCensus
open SimpleGraph

theorem edgeCount_of_oriented {n : ℕ} (l : Labels n) (hn : l.Nodup)
    (ho : l.all (fun e => decide (e.1 < e.2)) = true) : edgeCount l = l.length := by
  have ho' (e : Fin n × Fin n) (he : e ∈ l) : e.1 < e.2 :=
    of_decide_eq_true (List.all_eq_true.mp ho e he)
  have hi (a : Fin n × Fin n) (ha : a ∈ l) (b : Fin n × Fin n) (hb : b ∈ l)
      (he : s(a.1,a.2) = s(b.1,b.2)) : a = b := by
    rcases Sym2.eq_iff.mp he with h | h
    · exact Prod.ext h.1 h.2
    · have h₁ := ho' a ha
      have h₂ := ho' b hb
      rw [h.1, h.2] at h₁
      exact (lt_asymm h₁ h₂).elim
  have hset : (graphOf l).edgeFinset = edgesOf l := by
    ext e
    rw [mem_edgeFinset]
    simp only [graphOf, edgeSet_fromEdgeSet, Set.mem_sdiff,
      Finset.mem_coe, Sym2.mem_diagSet]
    refine and_iff_left_of_imp ?_
    intro he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    simpa only [Sym2.mk_isDiag_iff] using (ho' a ha).ne
  rw [edgeCount, hset, edgesOf, List.toFinset_card_of_nodup (hn.map_on hi), List.length_map]

/-- Check the supplied permutation on each vertex and each listed edge. -/
def witnessOnEdges {n : ℕ} (l : Labels n) (p : Fin n → Fin n) : Bool :=
  (List.finRange n).all (fun u => p (p u) == u) &&
    l.all (fun (u,v) => u == v ||
      (adjacent l (p u) (p v) &&
        !((p u == u && p v == v) || (p u == v && p v == u))))

theorem localFast_of_compact_witness {n : ℕ} [NeZero n] (l : Labels n)
    (xs : List (Fin n)) (h : witnessOnEdges l (evalChoice xs) = true) :
    localFast l = true := by
  apply localFast_of_witness l xs
  let p : Fin n → Fin n := evalChoice xs
  change witnessOnEdges l p = true at h
  rw [witnessOnEdges, Bool.and_eq_true] at h
  refine ⟨fun u => beq_iff_eq.mp (List.all_eq_true.mp h.1 u (List.mem_finRange u)), ?_⟩
  have oriented (u v : Fin n) (hn : u ≠ v) (hm : (u,v) ∈ l) :
      (graphOf l).Adj (p u) (p v) ∧
        ¬((p u = u ∧ p v = v) ∨ (p u = v ∧ p v = u)) := by
    have hv := List.all_eq_true.mp h.2 (u,v) hm
    simp [hn, adjacent_iff] at hv
    exact ⟨hv.1, by tauto⟩
  intro u v hadj
  have he := (adjacent_iff l u v).mpr hadj
  rw [adjacent, Bool.and_eq_true, Bool.or_eq_true] at he
  rcases he.2 with he | he
  · exact oriented u v hadj.ne (List.contains_iff_mem.mp he)
  · obtain ⟨ha, hb⟩ := oriented v u hadj.ne.symm (List.contains_iff_mem.mp he)
    exact ⟨ha.symm, by tauto⟩

theorem entryWeight_of_local_true {n : ℕ} (l : Labels n) {e : ℕ}
    (hw : localFast l = true) (he : edgeCount l = e) :
    entryWeight ⟨n, l⟩ = (e, n) := by
  change ((if localFast l then 1 else 2) * edgeCount l,
    (if localFast l then 1 else 2) * n) = _
  rw [hw, he]
  simp

end AndresRezan.ConnectedCensus
