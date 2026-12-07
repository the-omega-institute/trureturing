/- GID: D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree67/Batch2
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilEndpointFinite67To71.odd_endpoint_minimum_67_to_71; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree67.degree_67_checked
   digest: Check degree-67 parameter rows 34 through 67. -/
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree67.Tables
import D5.S3.Analytic.Polynomial.DencilEndpointPackedBatch

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_2_checked : endpointBatch 67 8 34 34 = true := by
  dencil_packed_short_batch tables 67 8 34 34

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree67
