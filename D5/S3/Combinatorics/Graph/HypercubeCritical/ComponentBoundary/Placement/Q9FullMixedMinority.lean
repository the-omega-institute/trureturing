/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9FullMixedMinority
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.InformationTheory.Hamming]
   utility: none
   digest: The minority opposite bank of a full mixed fibre has at most three vertices. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MixedOppositeBank

/-! The minority opposite bank in a full mixed five-cube fibre. -/

set_option autoImplicit false

namespace Q9FullMixedMinority

open Finset Q9MixedOppositeBank

/-- If the majority chosen bank `L` fills the distance-four sphere around
the minority singleton `x`, separation forces every point of opposite parity
in the minority bank `M` to be adjacent to `x`. Hence the degree bound at
`x` gives at most three points in `M`. -/
theorem full_mixed_minority (x : Q5) (L M : Finset Q5)
    (hLcard : L.card = 5)
    (hLdist : ∀ y ∈ L, hammingDist x y = 4)
    (hOdd : ∀ r ∈ M, Odd (hammingDist x r))
    (hSep : ∀ r ∈ M, ∀ y ∈ L, 2 ≤ hammingDist r y)
    (hDegreeX : neighborCount M x ≤ 3) :
    (∀ r ∈ M, hammingDist x r = 1) ∧ M.card ≤ 3 := by
  have hMdist : ∀ r ∈ M, hammingDist x r = 1 := by
    intro r hr
    by_contra hne
    have hodd := hOdd r hr
    have hfar : 2 ≤ hammingDist x r := by
      have hparity := Nat.odd_iff.mp hodd
      omega
    have hzero : neighborCount L r = 0 := by
      unfold neighborCount
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro y hy hadj
      have hsep := hSep r hr y hy
      omega
    -- The shell lemma excludes distance five and gives two neighbours at distance three.
    obtain ⟨_, _, _, hfull⟩ :=
      mixed_opposite_bank x L {r} (by omega) hLdist
        (by simpa using hodd) (by simpa using hfar) (by simp [hzero])
    have htwo := hfull hLcard r (mem_singleton_self r)
    omega
  exact ⟨hMdist, by
    simpa only [neighborCount, filter_eq_self.mpr hMdist] using hDegreeX⟩

end Q9FullMixedMinority
