/- GID: D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree71/Batch3
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilEndpointFinite67To71.odd_endpoint_minimum_67_to_71; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree71.degree_71_checked
   digest: Check degree-71 parameter rows 72 through 107. -/
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree71.Tables
import D5.S3.Analytic.Polynomial.DencilEndpointPackedBatch

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_3_checked : endpointBatch 71 8 72 36 = true := by
  dencil_packed_short_batch tables 71 8 72 36

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree71
