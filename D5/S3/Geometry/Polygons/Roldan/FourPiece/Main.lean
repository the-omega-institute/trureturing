/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/Main
   generality: I
   mirror-B: D5/B/S3/Geometry/Polygons/Roldan/FourPiece/Main
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Defect one is impossible for four noncongruent convex polyiamonds. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.TwoJunction.Regions
import D5.S3.Geometry.Polygons.Roldan.FourPiece.ThreeJunction.Normalization

/-! Defect one is impossible for four noncongruent convex polyiamonds. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan

open FourPiece

/-- The defect-one clause of Roldán's four-piece question. Every partition of
a positive-side lattice hexagon into four nonempty, pairwise noncongruent
convex polyiamonds has largest and smallest areas differing by other than
one elementary triangle. -/
theorem no_four_piece_defect_one {n : ℤ} {p : Pieces4}
    (hn : 0 < n) (hp : Partitions n p) (hnc : Noncongruent p) :
    defect p ≠ 1 := by
  rcases Int.even_or_odd n with he | ho
  · exact no_defect_one_even hn he hp
  · by_cases hn₁ : n = 1
    · subst n
      exact (no_pairwise_noncongruent_unit hp hnc).elim
    · intro hd
      have hn₂ : 2 ≤ n := by omega
      have hc : ¬ HasFullChord n p := by
        rintro ⟨a, k, hlo, hhi, h⟩
        exact odd_defect_one_no_full_chord hn₂ ho hp hd hlo hhi h
      rcases hp.graph_counts_without_chord hn hc with ⟨_, h3, h4, he⟩ | ⟨_, h3, h4, he⟩
      · obtain ⟨g, hg | hg⟩ := hp.two_junction_region_geometry hn hc h3 h4 he
        · exact no_defect_one_two_y_regions (by omega) (oriented_noncongruent hnc g)
            hg ((oriented_defect p g).trans hd)
        · exact no_defect_one_yt_regions (by omega) (oriented_noncongruent hnc g)
            hg ((oriented_defect p g).trans hd)
      · obtain ⟨g, hg⟩ := hp.pinwheel_of_three_junctions hn hc h3 h4 he
        have hdg := (oriented_defect p g).trans hd
        have hpg := oriented_partitions hp g
        exact no_defect_one_pinwheel_regions hn₂ (oriented_noncongruent hnc g)
          (pinwheel_regions_of_triangle_regions hn₂ ho hpg hdg hg) hdg

end D5.S3.Geometry.Polygons.Roldan
