import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.CatalogCover
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.CatalogReadout

/-! The ordinary and target Ramsey thresholds for the six-cycle.

For the chain interpretation, see Yoshida, arXiv:2612.02508v2, Definition 1.1.
-/

namespace YoshidaCycleProbe

/-- Every red–blue coloring of the complete graph on eight vertices has
a Yoshida Ramsey chain whose last link is a six-cycle. -/
theorem k8_hasChain (c : Coloring 8) : HasChain c := by
  obtain ⟨i, hi, h⟩ := cover8 c
  exact catalog8_hasChain i hi h

/--
info: 'YoshidaCycleProbe.k8_hasChain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms k8_hasChain

end YoshidaCycleProbe
