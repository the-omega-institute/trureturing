/- GID: D5/S3/Analytic/Polynomial/DencilConjecture24_1/Degree73/Batch3
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilConjecture24_1.dencil_conjecture_24_1; instance=D5/S3/Analytic/Polynomial/DencilConjecture24_1/Degree73.degree_73_checked
   digest: Check degree-73 parameter rows 74 through 110. -/
import D5.S3.Analytic.Polynomial.DencilConjecture24_1.Degree73.Tables
import D5.S3.Analytic.Polynomial.DencilEndpointPackedBatch

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

open private endpointBatch from D5.S3.Analytic.Polynomial.DencilEndpointPackedReplay
open private tables from D5.S3.Analytic.Polynomial.DencilConjecture24_1.Degree73.Tables

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch_3_checked : endpointBatch 73 8 74 37 = true := by
  dencil_packed_short_batch tables 73 8 74 37

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
