/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessComposition
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Combine the leafless bicyclic cases. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.DegreeFour
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.BarbellGamma
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.ThetaResult

open SimpleGraph MostafaPerfectReversal MostafaSpearmanGraph MostafaBarbell
open scoped Sym2

namespace MostafaLeafless

variable {V : Type*} {G : SimpleGraph V}

private theorem three_le_degree_at_attachment [Fintype V] [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) (c : G.Walk u u) (p : G.Path u v)
    (hc : c.IsCycle)
    (hinter : ∀ x, x ∈ c.support → x ∈ p.val.support → x = u) :
    3 ≤ G.degree u := by
  classical
  have hpath : ¬ p.val.Nil := Walk.not_nil_of_ne huv
  have hca := c.adj_snd hc.not_nil
  have hcb := (c.adj_penultimate hc.not_nil).symm
  have hpa := p.val.adj_snd hpath
  have hAB : c.snd ≠ c.penultimate := hc.snd_ne_penultimate
  have hAC : c.snd ≠ p.val.snd := fun e =>
    hca.ne' (hinter _ (c.getVert_mem_support _) (e ▸ p.val.getVert_mem_support _))
  have hBC : c.penultimate ≠ p.val.snd := fun e =>
    hcb.ne' (hinter _ (c.getVert_mem_support _) (e ▸ p.val.getVert_mem_support _))
  let neighbors : Finset V := {c.snd, c.penultimate, p.val.snd}
  have hsub : neighbors ⊆ G.neighborFinset u := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hca
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hcb
    · rw [Finset.mem_singleton.mp hx]
      exact hpa
  have hcard : neighbors.card = 3 := by simp [neighbors, hAB, hAC, hBC]
  simpa [hcard] using Finset.card_le_card hsub

private theorem triangle_barbell_profile [Fintype V] [DecidableRel G.Adj]
    (hG : G.Connected) (hm : G.edgeFinset.card = Fintype.card V + 1)
    (hleafless : ∀ x, G.degree x ≠ 1) {u v : V} (h : TriangleBarbell G u v) :
    G.degree u = 3 ∧ G.degree v = 3 ∧ ∀ x, x ≠ u → x ≠ v → G.degree x = 2 := by
  obtain ⟨c, d, p, hc, hd, hcd, hcp, hdp, _, _, _⟩ := h
  have huv : u ≠ v := fun e => hcd u c.start_mem_support (e ▸ d.start_mem_support)
  have hu := three_le_degree_at_attachment huv c p hc hcp
  have hv := three_le_degree_at_attachment huv.symm d ⟨p.val.reverse, p.property.reverse⟩ hd
    (by simpa only [Walk.support_reverse, List.mem_reverse] using hdp)
  rcases degree_profile G hG hm hleafless with ⟨w, _, hw⟩ | ⟨a, b, hab, ha, hb, htwo⟩
  · have h1 : u = w := by by_contra hne; specialize hw u hne; omega
    have h2 : v = w := by by_contra hne; specialize hw v hne; omega
    exact (huv (h1.trans h2.symm)).elim
  · have h1 : u = a ∨ u = b := by
      by_contra! hne
      have := htwo u hne.1 hne.2
      omega
    have h2 : v = a ∨ v = b := by
      by_contra! hne
      have := htwo v hne.1 hne.2
      omega
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact (huv rfl).elim
    · exact ⟨ha, hb, htwo⟩
    · exact ⟨hb, ha, fun x hxb hxa => htwo x hxa hxb⟩
    · exact (huv rfl).elim

/-- The sharp bound and native equality classification for connected leafless bicyclic graphs. -/
theorem gamma_leafless_bicyclic [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (hG : G.Connected) (hm : G.edgeFinset.card = Fintype.card V + 1)
    (hleafless : ∀ x, G.degree x ≠ 1) (hn : 10 ≤ Fintype.card V) :
    let γ := gamma (fun x => G.degree x) (betweenness G)
    let bound := (10 - (Fintype.card V : ℝ)) / ((Fintype.card V : ℝ) - 2)
    bound ≤ γ ∧ (γ = bound ↔ ∃ u v, TriangleBarbell G u v) := by
  dsimp only
  have hforward :
      ((10 - (Fintype.card V : ℝ)) / ((Fintype.card V : ℝ) - 2) ≤
        gamma (fun x => G.degree x) (betweenness G)) ∧
      (gamma (fun x => G.degree x) (betweenness G) =
        (10 - (Fintype.card V : ℝ)) / ((Fintype.card V : ℝ) - 2) →
        ∃ u v, TriangleBarbell G u v) := by
    rcases degree_profile G hG hm hleafless with ⟨hub, hfour, htwo⟩ |
      ⟨u, v, huv, hu, hv, htwo⟩
    · have hgamma := (MostafaWedge.degree_four_goodman_kruskal hG hm hfour htwo).2.2.2
      have hnR : (10 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
      have hlt : (10 - (Fintype.card V : ℝ)) / ((Fintype.card V : ℝ) - 2) < 1 :=
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans_lt zero_lt_one
      rw [hgamma]
      exact ⟨hlt.le, fun h => (hlt.ne h.symm).elim⟩
    · rcases MostafaTwoBranches.classify_exclusive hG huv hu hv htwo with
        ⟨hbar, _⟩ | ⟨hθ, _⟩
      · obtain ⟨hle, heq⟩ := attachedCycles_gamma hG hn hu hv htwo hbar
        exact ⟨hle, fun h => ⟨u, v, heq.mp h⟩⟩
      · have hlt := MostafaTheta.theta_gamma_gt hG huv hu hv htwo hn hθ
        exact ⟨hlt.le, fun h => (hlt.ne h.symm).elim⟩
  refine ⟨hforward.1, hforward.2, ?_⟩
  rintro ⟨u, v, hbar⟩
  obtain ⟨hu, hv, htwo⟩ := triangle_barbell_profile hG hm hleafless hbar
  obtain ⟨c, d, p, hc, hd, hcd, hcp, hdp, hcover, h₃, h₃'⟩ := hbar
  exact (barbell_gamma hG hn hu hv htwo p hc hd hcd hcp hdp hcover).2.mpr ⟨h₃, h₃'⟩

end MostafaLeafless
