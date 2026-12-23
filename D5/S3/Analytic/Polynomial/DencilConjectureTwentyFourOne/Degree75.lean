/- GID: D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree75
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilEndpointFinite67To75.odd_endpoint_minimum_67_to_75; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree75.degree_75_checked
   digest: Discharge the degree-75 checker obligation for Dencil Conjecture 24.1. -/
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree75.Batch1
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree75.Batch2
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree75.Batch3
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree75.Batch4

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

open Degree75 (batch_1_checked)
open Degree75 (batch_2_checked)
open Degree75 (batch_3_checked)
open Degree75 (batch_4_checked)

theorem degree_75_checked : checkEndpointMinimum 75 8 = true := by
  apply endpointBatch_complete
  have firstHalf := endpointBatch_append 75 8 0 38 38 batch_1_checked batch_2_checked
  have secondHalf := endpointBatch_append 75 8 76 38 35
    batch_3_checked batch_4_checked
  exact endpointBatch_append 75 8 0 76 73 firstHalf secondHalf

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
