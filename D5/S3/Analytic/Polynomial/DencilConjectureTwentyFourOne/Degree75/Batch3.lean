/- GID: D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree75/Batch3
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilEndpointFinite67To75.odd_endpoint_minimum_67_to_75; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree75.degree_75_checked
   digest: Check degree-75 parameter rows 76 through 113. -/
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree75.Tables
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree75.Replay

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree75

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_3_checked : endpointBatch 75 8 76 38 = true := by
  dencil_degree75_batch tables 8 76 38

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree75
