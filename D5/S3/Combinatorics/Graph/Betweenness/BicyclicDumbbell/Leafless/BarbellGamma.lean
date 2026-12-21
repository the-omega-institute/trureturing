/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/BarbellGamma
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove the sharp gamma bound in the barbell case. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.Barbell
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.GammaBridge

open SimpleGraph MostafaPerfectReversal

namespace MostafaBarbell

noncomputable section
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
variable {u v : V} {c : G.Walk u u} {d : G.Walk v v}

def TriangleBarbell (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ (c : G.Walk u u) (d : G.Walk v v) (p : G.Path u v),
    c.IsCycle ∧ d.IsCycle ∧
    (∀ x, x ∈ c.support → x ∉ d.support) ∧
    (∀ x, x ∈ c.support → x ∈ p.val.support → x = u) ∧
    (∀ x, x ∈ d.support → x ∈ p.val.support → x = v) ∧
    c.edgeSet ∪ d.edgeSet ∪ p.val.edgeSet = G.edgeSet ∧ c.length = 3 ∧ d.length = 3

theorem barbell_gamma (hG : G.Connected) (hn : 10 ≤ Fintype.card V)
    (hu : G.degree u = 3) (hv : G.degree v = 3)
    (htwo : ∀ x, x ≠ u → x ≠ v → G.degree x = 2)
    (p : G.Path u v) (hc : c.IsCycle) (hd : d.IsCycle)
    (hcd : ∀ x, x ∈ c.support → x ∉ d.support)
    (hcp : ∀ x, x ∈ c.support → x ∈ p.val.support → x = u)
    (hdp : ∀ x, x ∈ d.support → x ∈ p.val.support → x = v)
    (hcover : c.edgeSet ∪ d.edgeSet ∪ p.val.edgeSet = G.edgeSet) :
    let γ := gamma (fun x => G.degree x) (MostafaSpearmanGraph.betweenness G)
    let bound := (10 - (Fintype.card V : ℝ)) / ((Fintype.card V : ℝ) - 2)
    bound ≤ γ ∧ (γ = bound ↔ c.length = 3 ∧ d.length = 3) := by
  obtain ⟨hpos, hle, heq, _⟩ := barbell_counts hG hn hu hv htwo p hc hd hcd hcp hdp hcover
  obtain ⟨h₁,h₂⟩ := gamma_count_iff hn hpos
  exact ⟨h₁.mpr hle,h₂.trans heq⟩

/-- Consumes the native attached-cycle case of the two-degree-three classifier. -/
theorem attachedCycles_gamma (hG : G.Connected) (hn : 10 ≤ Fintype.card V)
    (hu : G.degree u = 3) (hv : G.degree v = 3)
    (htwo : ∀ x, x ≠ u → x ≠ v → G.degree x = 2)
    (hbar : MostafaTwoBranches.AttachedCycles G u v) :
    let γ := gamma (fun x => G.degree x) (MostafaSpearmanGraph.betweenness G)
    let bound := (10 - (Fintype.card V : ℝ)) / ((Fintype.card V : ℝ) - 2)
    bound ≤ γ ∧ (γ = bound ↔ TriangleBarbell G u v) := by
  obtain ⟨c,d,p,hc,hd,hcd,hcp,hdp,_,_,_,hcover⟩ := hbar
  obtain ⟨hle,heq⟩ := barbell_gamma hG hn hu hv htwo p hc hd hcd hcp hdp hcover
  refine ⟨hle,⟨fun h => ⟨c,d,p,hc,hd,hcd,hcp,hdp,hcover,heq.mp h⟩,?_⟩⟩
  rintro ⟨c',d',p',hc',hd',hcd',hcp',hdp',hcover',h₃,h₃'⟩
  exact (barbell_gamma hG hn hu hv htwo p' hc' hd' hcd' hcp' hdp' hcover').2.mpr ⟨h₃,h₃'⟩

end
end MostafaBarbell
