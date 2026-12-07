/- GID: D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree25
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilEndpointFinite25.endpoint_minimum_degree_25; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree25.degree_25_checked
   digest: Discharge the degree-25 checker obligation for Dencil Conjecture 24.1. -/
import D5.S3.Analytic.Polynomial.DencilEndpointPackedBatch

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def degree25Tables : PackedEndpointTables 25 := by
  dencil_packed_tables 25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem degree_25_checked : checkEndpointMinimum 25 8 = true := by
  apply endpointBatch_complete
  dencil_packed_short_batch degree25Tables 25 8 0 49

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
