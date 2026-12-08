/- GID: D5/S3/Geometry/AngularReadouts/TwoSlotRookVNP
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TwoSlotRookVNP
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every distinct pair of retained slots in the cubic rook window family has a polynomial-size division-free Boolean-sum witness over the rationals. -/
import D5.S3.Geometry.AngularReadouts.TwoSlotRookPermanent
import D5.S3.Geometry.AngularReadouts.TwoSlotGuardedVNP

namespace D5.S3.Geometry.AngularReadouts.TwoSlotRookVNP
open FreeSlotPolynomial GuardedPaletteWitness FreeSlotBooleanWitness FreeSlotPermanent TwoSlotRookPermanent MvPolynomial
set_option autoImplicit false

noncomputable def family (a b : Name) : Statement.Family ℚ where
  vars k := Fin (frames k) × Bool
  poly := polynomial a b

theorem member (a b : Name) (distinct : a≠b) : family a b ∈ Statement.VNP ℚ := by
  apply TwoSlotGuardedVNP.member a b distinct (fun k => steps k) (fun k => IntervalDifferenceCompiler.compile (boardBans k))
  intro k
  change 80000*(frames k+(windows k).length+1) ≤ _
  rw [(resources k).1,(resources k).2]; ring_nf; omega

end D5.S3.Geometry.AngularReadouts.TwoSlotRookVNP
