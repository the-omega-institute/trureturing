/- GID: D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree69/Batch4
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne.dencil_conjecture_24_1; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree69.degree_69_checked
   digest: Check degree-69 parameter rows 105 through 136. -/
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree69.Tables
import D5.S3.Analytic.Polynomial.DencilEndpointPackedBatch

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree69

open private endpointBatch from D5.S3.Analytic.Polynomial.DencilEndpointPackedReplay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch_4_checked : endpointBatch 69 8 105 32 = true := by
  dencil_packed_short_batch tables 69 8 105 32

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree69
