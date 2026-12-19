/- GID: D5/S3/Combinatorics/Graph/TriangleFactors/Basic
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/TriangleFactors/Basic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Triangle factors partition the vertex set into triangles, and uniform independent blow-ups pull back adjacency to clones. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace D5.S3.Combinatorics.Graph.TriangleFactors.MagyarMartinTriangleFactors

/-- A partition of the entire vertex set into three-vertex cliques. -/
def HasTriangleFactor {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ F : Finset (Finset V), (∀ T ∈ F, G.IsNClique 3 T) ∧
    (∀ v : V, ∃! T, T ∈ F ∧ v ∈ T)

/-- An edge joins two clones exactly when their original vertices are adjacent. -/
def blowUp {V : Type*} (G : SimpleGraph V) (t : ℕ) : SimpleGraph (V × Fin t) :=
  G.comap Prod.fst

end D5.S3.Combinatorics.Graph.TriangleFactors.MagyarMartinTriangleFactors
