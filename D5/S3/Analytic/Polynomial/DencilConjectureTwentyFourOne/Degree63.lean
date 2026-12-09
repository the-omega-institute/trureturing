/- GID: D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree63
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne.dencil_conjecture_24_1; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree63.degree_63_checked
   digest: Discharge the degree-63 checker obligation for Dencil Conjecture 24.1. -/
import D5.S3.Analytic.Polynomial.DencilEndpointStagedBatch

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum


section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private noncomputable def tables : PackedEndpointTables 63 := by
  dencil_packed_tables 63

private theorem batch_0 : endpointBatch 63 8 0 12 = true := by
  dencil_staged_batch tables 63 8 0 12

private theorem batch_12 : endpointBatch 63 8 12 12 = true := by
  dencil_staged_batch tables 63 8 12 12

private theorem batch_24 : endpointBatch 63 8 24 12 = true := by
  dencil_staged_batch tables 63 8 24 12

private theorem batch_36 : endpointBatch 63 8 36 12 = true := by
  dencil_staged_batch tables 63 8 36 12

private theorem batch_48 : endpointBatch 63 8 48 12 = true := by
  dencil_staged_batch tables 63 8 48 12

private theorem batch_60 : endpointBatch 63 8 60 12 = true := by
  dencil_staged_batch tables 63 8 60 12

private theorem batch_72 : endpointBatch 63 8 72 12 = true := by
  dencil_staged_batch tables 63 8 72 12

private theorem batch_84 : endpointBatch 63 8 84 12 = true := by
  dencil_staged_batch tables 63 8 84 12

private theorem batch_96 : endpointBatch 63 8 96 12 = true := by
  dencil_staged_batch tables 63 8 96 12

private theorem batch_108 : endpointBatch 63 8 108 12 = true := by
  dencil_staged_batch tables 63 8 108 12

private theorem batch_120 : endpointBatch 63 8 120 5 = true := by
  dencil_staged_batch tables 63 8 120 5

end

theorem degree_63_checked : checkEndpointMinimum 63 8 = true := by
  apply endpointBatch_complete
  have rows_24 := endpointBatch_append 63 8 0 12 12 batch_0 batch_12
  have rows_36 := endpointBatch_append 63 8 0 24 12 rows_24 batch_24
  have rows_48 := endpointBatch_append 63 8 0 36 12 rows_36 batch_36
  have rows_60 := endpointBatch_append 63 8 0 48 12 rows_48 batch_48
  have rows_72 := endpointBatch_append 63 8 0 60 12 rows_60 batch_60
  have rows_84 := endpointBatch_append 63 8 0 72 12 rows_72 batch_72
  have rows_96 := endpointBatch_append 63 8 0 84 12 rows_84 batch_84
  have rows_108 := endpointBatch_append 63 8 0 96 12 rows_96 batch_96
  have rows_120 := endpointBatch_append 63 8 0 108 12 rows_108 batch_108
  exact endpointBatch_append 63 8 0 120 5 rows_120 batch_120

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
