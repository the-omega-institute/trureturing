/- GID: D5/S3/Geometry/Polygons/ThinRings/Minimum
   generality: G
   mirror-B: D5/B/S3/Geometry/Polygons/ThinRings/Minimum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp thin-ring neighborhood bounds at every positive integer radius. -/

module

public import D5.S3.Geometry.Polygons.MehrdadThinRing
import all D5.S3.Geometry.Polygons.ThinRings.FacetProfiles
import all D5.S3.Geometry.Polygons.ThinRings.SectorSeparation
import all D5.S3.Geometry.Polygons.ThinRings.BoundaryWalk
import all D5.S3.Geometry.Polygons.ThinRings.LeftEndpoints
import all D5.S3.Geometry.Polygons.ThinRings.VertexCounts
import all D5.S3.Geometry.Polygons.ThinRings.SmallRadii
public import Mathlib.Analysis.Convex.Extreme

/-! Sharp thin-ring neighborhood bounds at every positive integer radius. -/

namespace MehrdadAllRadii
open MehrdadThinRing

/-- Every ring center of the original normalized hull has the required
closed-neighborhood count, for every positive integer radius. -/
public theorem thin_ring_lower {n : ℕ} (hn : 1 ≤ n) {p : ℤ × ℤ}
    (hp : p ∈ ring (hull n) n) :
    2 * n * n + 2 * n + 1 ≤ (neighbors (hull n) n p).card := by
  by_cases hN : n ≤ 6
  · exact small_radius_lower hn hN hp
  · apply MehrdadZonotopeRows.core_of_left_counts (by omega) _ hp
    intro y hy hy'
    apply hullNeighbors_lower_of_integralRepresentation
    have hy0 : 0 ≤ y := by
      have hs : 0 ≤ MehrdadFacets.sectorStart n := by
        unfold MehrdadFacets.sectorStart
        omega
      exact hs.trans hy
    exact left_endpoint_integral hn hy0 (by omega)

/-- The sharp minimum closed-neighborhood count on the original thin ring,
attained at a lattice vertex. -/
public theorem thin_ring_minimum {n : ℕ} (hn : 1 ≤ n) :
    (∀ p ∈ ring (hull n) n,
      2 * n * n + 2 * n + 1 ≤ (neighbors (hull n) n p).card) ∧
    ∃ p ∈ ring (hull n) n,
      embed p ∈ (hull n).extremePoints ℝ ∧
      (neighbors (hull n) n p).card = 2 * n * n + 2 * n + 1 := by
  obtain ⟨p, hp⟩ := exists_lattice_vertex n
  exact ⟨fun _ hq => thin_ring_lower hn hq, p, vertex_mem_ring hp, hp, (vertex_counts hp).1⟩

end MehrdadAllRadii
