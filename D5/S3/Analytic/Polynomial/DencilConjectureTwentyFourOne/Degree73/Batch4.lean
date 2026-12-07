/- GID: D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree73/Batch4
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilEndpointFinite67To75.odd_endpoint_minimum_67_to_75; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree73.degree_73_checked
   digest: Check degree-73 parameter rows 111 through 144. -/
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree73.Tables
import D5.S3.Analytic.Polynomial.DencilEndpointPackedBatch

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree73

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_4_checked : endpointBatch 73 8 111 34 = true := by
  dencil_packed_short_batch tables 73 8 111 34

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree73
