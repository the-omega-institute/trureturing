/- GID: D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree71
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilEndpointFinite67To75.odd_endpoint_minimum_67_to_75; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree71.degree_71_checked
   digest: Discharge the degree-71 checker obligation for Dencil Conjecture 24.1. -/
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree71.Batch1
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree71.Batch2
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree71.Batch3
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree71.Batch4

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

open Degree71 (batch_1_checked)
open Degree71 (batch_2_checked)
open Degree71 (batch_3_checked)
open Degree71 (batch_4_checked)

theorem degree_71_checked : checkEndpointMinimum 71 8 = true := by
  apply endpointBatch_complete
  have firstHalf := endpointBatch_append 71 8 0 36 36 batch_1_checked batch_2_checked
  have secondHalf := endpointBatch_append 71 8 72 36 33
    batch_3_checked batch_4_checked
  exact endpointBatch_append 71 8 0 72 69 firstHalf secondHalf

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
