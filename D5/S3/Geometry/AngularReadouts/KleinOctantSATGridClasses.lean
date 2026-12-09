/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATGridClasses
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATGridClasses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The grid indexed by actual SAT input length admits a polynomially bounded Boolean-sum witness. The imported permanent bound gives the opposite exact-circuit VP result for that same family. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATGridPermanent
import D5.S3.Geometry.AngularReadouts.KleinOctantUnrestrictedVNP

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATGridClasses
set_option autoImplicit false

open KleinOctantSATProjectionSize KleinOctantUnrestrictedVNP

theorem member : gridFamily ∈ Statement.VNP ℚ :=
  grid_member (fun n => n+n*2) (fun n => n*2+1)
    (addB idB (multB idB (constB 2))) (addB (multB idB (constB 2)) (constB 1))

theorem classification : gridFamily ∈ Statement.VNP ℚ ∧ gridFamily ∉ Statement.VP ℚ :=
  ⟨member,KleinOctantSATGridPermanent.not_vp⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantSATGridClasses
