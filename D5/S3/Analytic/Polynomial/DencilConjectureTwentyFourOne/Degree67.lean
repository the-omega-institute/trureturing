/- GID: D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree67
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilEndpointFinite67To75.odd_endpoint_minimum_67_to_75; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree67.degree_67_checked
   digest: Discharge the degree-67 checker obligation for Dencil Conjecture 24.1. -/
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree67.Batch1
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree67.Batch2
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree67.Batch3
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree67.Batch4

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

open Degree67 (batch_1_checked)
open Degree67 (batch_2_checked)
open Degree67 (batch_3_checked)
open Degree67 (batch_4_checked)

theorem degree_67_checked : checkEndpointMinimum 67 8 = true := by
  apply endpointBatch_complete
  have firstHalf := endpointBatch_append 67 8 0 34 34 batch_1_checked batch_2_checked
  have secondHalf := endpointBatch_append 67 8 68 34 31
    batch_3_checked batch_4_checked
  exact endpointBatch_append 67 8 0 68 65 firstHalf secondHalf

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
