/- GID: D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree39
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne.dencil_conjecture_24_1; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree39.degree_39_checked
   digest: Discharge the degree-39 checker obligation for Dencil Conjecture 24.1. -/
import D5.S3.Analytic.Polynomial.DencilEndpointPackedReplay

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem degree_39_checked : checkEndpointMinimum 39 8 = true := by
  dencil_packed_check 39 8

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
