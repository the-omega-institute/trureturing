/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/Targets
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Give the threshold-eight targets and the isomorphisms from the witness labels to their census labels. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven.ChainWitness

/-! Give the threshold-eight targets and the isomorphisms from the witness labels to their census labels. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEight

open SimpleGraph YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

def zEdges : Edges 6 := ![(0,4), (1,4), (2,4), (0,5), (1,5), (3,5)]
def rEdges : Edges 6 := ![(0,3), (0,4), (1,4), (0,5), (1,5), (2,5)]
def cEdges : Edges 6 := ![(0,3), (1,4), (2,4), (0,5), (1,5), (2,5)]


theorem z_ne : ∀ i, (zEdges i).1 ≠ (zEdges i).2 := by decide
theorem r_ne : ∀ i, (rEdges i).1 ≠ (rEdges i).2 := by decide
theorem c_ne : ∀ i, (cEdges i).1 ≠ (cEdges i).2 := by decide

theorem z_distinct : Function.Injective (YoshidaSeven.ChainWitness.edge zEdges) := by decide
theorem r_distinct : Function.Injective (YoshidaSeven.ChainWitness.edge rEdges) := by decide
theorem c_distinct : Function.Injective (YoshidaSeven.ChainWitness.edge cEdges) := by decide

abbrev zTarget := graph zEdges z_ne
abbrev rTarget := graph rEdges r_ne
abbrev cTarget := graph cEdges c_ne

private def zCensusEdges : Edges 6 := ![(0,4), (2,4), (3,4), (1,5), (2,5), (3,5)]
private def rCensusEdges : Edges 6 := ![(2,3), (0,4), (2,4), (1,5), (3,5), (4,5)]
private def cCensusEdges : Edges 6 := ![(0,3), (1,4), (2,4), (1,5), (2,5), (3,5)]


private theorem zCensus_ne : ∀ i, (zCensusEdges i).1 ≠ (zCensusEdges i).2 := by decide
private theorem rCensus_ne : ∀ i, (rCensusEdges i).1 ≠ (rCensusEdges i).2 := by decide
private theorem cCensus_ne : ∀ i, (cCensusEdges i).1 ≠ (cCensusEdges i).2 := by decide

abbrev zCensus := graph zCensusEdges zCensus_ne
abbrev rCensus := graph rCensusEdges rCensus_ne
abbrev cCensus := graph cCensusEdges cCensus_ne

private def zRelabel : Fin 6 → Fin 6 := ![2,3,0,1,4,5]
private def rRelabel : Fin 6 → Fin 6 := ![4,3,1,0,2,5]
private def cRelabel : Fin 6 → Fin 6 := ![3,1,2,0,4,5]

private def isoOfRelabel {G H : SimpleGraph (Fin 6)} (p q : Fin 6 → Fin 6)
    (hl : Function.LeftInverse q p) (hr : Function.RightInverse q p)
    (h : ∀ a b, H.Adj (p a) (p b) ↔ G.Adj a b) : G ≃g H :=
  ⟨⟨p, q, hl, hr⟩, h _ _⟩

def zCensusIso : zTarget ≃g zCensus :=
  isoOfRelabel zRelabel zRelabel (by decide) (by decide) (by
    change ∀ a b : Fin 6,
      (∃ i ∈ Finset.univ, YoshidaSeven.ChainWitness.edge zCensusEdges i = s(zRelabel a,zRelabel b)) ↔
      (∃ i ∈ Finset.univ, YoshidaSeven.ChainWitness.edge zEdges i = s(a,b))
    decide)

def rCensusIso : rTarget ≃g rCensus :=
  isoOfRelabel rRelabel ![3,2,4,1,0,5] (by decide) (by decide) (by
    change ∀ a b : Fin 6,
      (∃ i ∈ Finset.univ, YoshidaSeven.ChainWitness.edge rCensusEdges i = s(rRelabel a,rRelabel b)) ↔
      (∃ i ∈ Finset.univ, YoshidaSeven.ChainWitness.edge rEdges i = s(a,b))
    decide)

def cCensusIso : cTarget ≃g cCensus :=
  isoOfRelabel cRelabel cRelabel (by decide) (by decide) (by
    change ∀ a b : Fin 6,
      (∃ i ∈ Finset.univ, YoshidaSeven.ChainWitness.edge cCensusEdges i = s(cRelabel a,cRelabel b)) ↔
      (∃ i ∈ Finset.univ, YoshidaSeven.ChainWitness.edge cEdges i = s(a,b))
    decide)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEight
