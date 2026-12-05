/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/CensusReduction
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/CensusReduction
   mirror-E: none(waiver:deficit-six-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.sixEdgeCensusComplete; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/CensusReduction.support_iso_of_certified
   digest: The checked orbit classification transports back to arbitrary nonisolated six-edge complements. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.CensusWitnessLabels

namespace AndresRezan.Census

open SimpleGraph

/-- Normalize a witness, apply the orbit certificates, and recover an ordinary graph isomorphism. -/
theorem support_iso_of_certified {b : ℕ} (a : SupportGraphs b 6)
    (cert : ∀ k, 2 * k ≤ a.val.1.val → Certified targets a.val.1.val k) :
    ∃ i : Fin 22, Nonempty (a.val.2 ≃g (sixEdgeWitness i).val.2) := by
  classical
  let n := a.val.1.val
  let G : SimpleGraph (Fin n) := a.val.2
  obtain ⟨σ, hσ⟩ := a.property.2.2
  obtain ⟨k, hk, p, hp⟩ := exists_normal_conjugacy σ.toEquiv hσ.1
  obtain ⟨states, hbase, hstep, hlast⟩ := cert k hk
  let S := G.edgeFinset
  let E := S.image (Sym2.map p)
  have hcard : S.card = 6 := by
    simpa only [S, G, edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card]
      using a.property.2.1
  have hEcard : E.card = 2 * 3 := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective p.injective), hcard]
  have haction (e : Sym2 (Fin n)) :
      (e.map p).map (act n k) = (e.map σ).map p := by
    induction e using Sym2.ind with
    | _ x y =>
      change s(act n k (p x), act n k (p y)) = s(p (σ.toEquiv x), p (σ.toEquiv y))
      rw [hp x, hp y]
  have hdiag : ∀ e ∈ E, ¬ e.IsDiag := by
    rintro _ he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    exact fun hd ↦ G.not_isDiag_of_mem_edgeFinset hx ((Sym2.isDiag_map p.injective).mp hd)
  have hclosed : ∀ e ∈ E, e.map (act n k) ∈ E := by
    rintro _ he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    rw [haction]
    exact Finset.mem_image.mpr
      ⟨_, mem_edgeFinset.mpr (σ.mapEdgeSet ⟨x, mem_edgeFinset.mp hx⟩).property, rfl⟩
  have hmove : ∀ e ∈ E, e.map (act n k) ≠ e := by
    rintro _ he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    rw [haction]
    exact fun heq ↦ hσ.2 x (mem_edgeFinset.mp hx) (Sym2.map.injective p.injective heq)
  obtain ⟨q, _, l, hl, hq⟩ :=
    reaches_of_steps hk states hbase hstep (m := 3) (Nat.le_refl _) E hEcard hdiag hclosed hmove
  have hG : fromEdgeSet (↑S : Set (Sym2 (Fin n))) = G := by
    rw [coe_edgeFinset, fromEdgeSet_edgeSet]
  have e₁ := fromEdgeSet_image_iso S p
  rw [hG] at e₁
  have e₂ := fromEdgeSet_image_iso E q
  rw [hq] at e₂
  let e : G ≃g graphOf l := e₁.trans e₂
  have hw : ∀ v, ∃ u, (graphOf l).Adj v u := by
    intro v
    have h : e.symm v ∈ G.support := by
      rw [show G.support = Set.univ from a.property.1]
      exact Set.mem_univ _
    obtain ⟨u, hu⟩ := G.mem_support.mp h
    exact ⟨e u, by simpa only [e.apply_symm_apply] using e.map_adj_iff.mpr hu⟩
  obtain ⟨i, ⟨ei⟩⟩ := hlast l hl hw
  obtain ⟨ej⟩ := targetIso i
  exact ⟨i, ⟨e.trans (ei.trans ej)⟩⟩

end AndresRezan.Census
