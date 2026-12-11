/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/MixedPairFloor
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CompleteGraphProducts/MixedPairFloor
   mirror-E: none(waiver:kernel-checked-floor-certificates)
   anchors: []
   utility: none
   digest: The strict mixed-pair replay supplies the one-ninth cutoff floor. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourFactorReduction
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.TripleFloors

set_option autoImplicit false

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts

/-- The strict replay for shifted orders two and three implies the cutoff's
weak one-ninth floor at the same vertex and time. -/
theorem mixedPairFloor : MixedPairFloor :=
  fun u t => (pair23_strict_floor u t).le

end D5.S3.Quantum.Dynamics.CompleteGraphProducts
