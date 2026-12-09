/- GID: D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree75/Batch4
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilEndpointFinite67To75.odd_endpoint_minimum_67_to_75; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree75.degree_75_checked
   digest: Check degree-75 parameter rows 114 through 148. -/
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree75.Tables
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree75.Replay

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree75

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_4_checked : endpointBatch 75 8 114 35 = true := by
  dencil_degree75_batch tables 8 114 35

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree75
