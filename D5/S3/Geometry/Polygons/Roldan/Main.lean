/- GID: D5/S3/Geometry/Polygons/Roldan/Main
   generality: I
   mirror-B: D5/B/S3/Geometry/Polygons/Roldan/Main
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: The exact three-piece defect of a triangular-lattice hexagon. -/

import D5.S3.Geometry.Polygons.Roldan.InteriorTriple
import D5.S3.Geometry.Polygons.Roldan.ChordBound

/-! The exact three-piece defect of a triangular-lattice hexagon. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.Classification

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces

/-- Every convex whole-cell three-piece partition is a two-chord or Y partition. -/
private theorem classify_partition {n : ℤ} {p : Pieces} (hp : p.Partitions n) :
    TwoChordForm n p ∨ YForm n p := by
  have hn : 0 < n := by
    obtain ⟨c,hc⟩ := hp.2.2.2.2.1
    have hmem : c ∈ (hex n).cells := hp.1 ▸ Finset.mem_union_left _
      (Finset.mem_union_left _ hc)
    have hw := ((hex n).mem_cells c).mp hmem
    have hlo : -n ≤ c.x := hw.1
    have hhi : c.x+1 ≤ n := hw.2.1
    omega
  by_cases ht : HasInteriorTriple n p
  · exact classify_of_interiorTriple hn hp ht
  · exact Or.inl (twoChord_of_noInteriorTriple hn hp ht)

private theorem exhaustiveClassification : ExhaustiveClassification :=
  fun _ _ _ hp => classify_partition hp

open _root_.D5.S3.Geometry.Polygons.Roldan.Defect

/-- The exact minimum in doubled-defect units. -/
private theorem minimum_at_source_floor (n : ℕ) (hn : 2 ≤ n) :
    let k : ℤ := (⌊(n : ℝ) * Real.sqrt 3⌋₊ : ℕ)
    Attainable n (candidate n k) ∧ ∀ d, Attainable n d → candidate n k ≤ d :=
  TwoChord.minimum_at_source_floor n hn exhaustiveClassification

end D5.S3.Geometry.Polygons.Roldan.Classification

namespace D5.S3.Geometry.Polygons.Roldan

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Defect
open _root_.D5.S3.Geometry.Polygons.Roldan.Classification

/-- Roldán, *The Sophie Taeuber-Arp Problem*, Conjecture 6.3.
The defect is the largest piece area minus the smallest, with one unit per lattice triangle.
The candidate uses only the lower chord length at orders two and three. -/
theorem roldan_three_piece_defect_minimum (n : ℕ) (hn : 2 ≤ n) :
    let k : ℤ := (⌊(n : ℝ) * Real.sqrt 3⌋₊ : ℕ)
    IsLeast
      {d : ℤ | ∃ p : Pieces, p.Partitions n ∧ p.Noncongruent ∧
        spread p.first.card p.second.card p.third.card = d}
      (candidate n k / 2) := by
  dsimp only
  obtain ⟨⟨p, hp, hnc, hd⟩, hmin⟩ := Classification.minimum_at_source_floor n hn
  have hd' : spread p.first.card p.second.card p.third.card =
      candidate n (⌊(n : ℝ) * Real.sqrt 3⌋₊ : ℕ) / 2 := by
    unfold doubledDefect at hd
    omega
  refine ⟨⟨p, hp, hnc, hd'⟩, ?_⟩
  rintro d ⟨q, hq, hqnc, rfl⟩
  have h := hmin _ ⟨q, hq, hqnc, rfl⟩
  unfold doubledDefect at h
  omega

end D5.S3.Geometry.Polygons.Roldan
