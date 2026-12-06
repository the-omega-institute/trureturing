/- GID: D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree71/Batch4
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne.dencil_conjecture_24_1; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree71.degree_71_checked
   digest: Check degree-71 parameter rows 108 through 140. -/
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree71.Tables
import D5.S3.Analytic.Polynomial.DencilEndpointPackedBatch

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree71

open private endpointBatch from D5.S3.Analytic.Polynomial.DencilEndpointPackedReplay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_4_checked : endpointBatch 71 8 108 33 = true := by
  dencil_packed_short_batch tables 71 8 108 33

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree71
