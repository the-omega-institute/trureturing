/- GID: D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree73
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilEndpointFinite67To75.odd_endpoint_minimum_67_to_75; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree73.degree_73_checked
   digest: Discharge the degree-73 checker obligation for Dencil Conjecture 24.1. -/
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree73.Batch1
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree73.Batch2
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree73.Batch3
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree73.Batch4

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

open Degree73 (batch_1_checked)
open Degree73 (batch_2_checked)
open Degree73 (batch_3_checked)
open Degree73 (batch_4_checked)

theorem degree_73_checked : checkEndpointMinimum 73 8 = true := by
  apply endpointBatch_complete
  have firstHalf := endpointBatch_append 73 8 0 37 37 batch_1_checked batch_2_checked
  have secondHalf := endpointBatch_append 73 8 74 37 34
    batch_3_checked batch_4_checked
  exact endpointBatch_append 73 8 0 74 71 firstHalf secondHalf

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
