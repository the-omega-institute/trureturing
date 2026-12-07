/- GID: D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree69
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilEndpointFinite67To75.odd_endpoint_minimum_67_to_75; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree69.degree_69_checked
   digest: Discharge the degree-69 checker obligation for Dencil Conjecture 24.1. -/
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree69.Batch1
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree69.Batch2
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree69.Batch3
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree69.Batch4

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

open Degree69 (batch_1_checked)
open Degree69 (batch_2_checked)
open Degree69 (batch_3_checked)
open Degree69 (batch_4_checked)

theorem degree_69_checked : checkEndpointMinimum 69 8 = true := by
  apply endpointBatch_complete
  have firstHalf := endpointBatch_append 69 8 0 35 35 batch_1_checked batch_2_checked
  have secondHalf := endpointBatch_append 69 8 70 35 32
    batch_3_checked batch_4_checked
  exact endpointBatch_append 69 8 0 70 67 firstHalf secondHalf

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
