/- GID: D5/S3/Analytic/Polynomial/DencilConjecture24_1/Degree67
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilConjecture24_1.dencil_conjecture_24_1; instance=D5/S3/Analytic/Polynomial/DencilConjecture24_1/Degree67.degree_67_checked
   digest: Discharge the degree-67 checker obligation for Dencil Conjecture 24.1. -/
import D5.S3.Analytic.Polynomial.DencilConjecture24_1.Degree67.Batch1
import D5.S3.Analytic.Polynomial.DencilConjecture24_1.Degree67.Batch2
import D5.S3.Analytic.Polynomial.DencilConjecture24_1.Degree67.Batch3
import D5.S3.Analytic.Polynomial.DencilConjecture24_1.Degree67.Batch4

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

open private endpointBatch_append endpointBatch_complete from D5.S3.Analytic.Polynomial.DencilEndpointPackedReplay
open private batch_1_checked from D5.S3.Analytic.Polynomial.DencilConjecture24_1.Degree67.Batch1
open private batch_2_checked from D5.S3.Analytic.Polynomial.DencilConjecture24_1.Degree67.Batch2
open private batch_3_checked from D5.S3.Analytic.Polynomial.DencilConjecture24_1.Degree67.Batch3
open private batch_4_checked from D5.S3.Analytic.Polynomial.DencilConjecture24_1.Degree67.Batch4

private theorem degree_67_checked : checkEndpointMinimum 67 8 = true := by
  apply endpointBatch_complete
  have firstHalf := endpointBatch_append 67 8 0 34 34 batch_1_checked batch_2_checked
  have secondHalf := endpointBatch_append 67 8 68 34 31
    batch_3_checked batch_4_checked
  exact endpointBatch_append 67 8 0 68 65 firstHalf secondHalf

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
