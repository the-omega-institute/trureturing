/- GID: D5/S3/Analytic/Polynomial/DencilConjecture24_1/Degree67/Batch4
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilConjecture24_1.dencil_conjecture_24_1; instance=D5/S3/Analytic/Polynomial/DencilConjecture24_1/Degree67.degree_67_checked
   digest: Check degree-67 parameter rows 102 through 132. -/
import D5.S3.Analytic.Polynomial.DencilConjecture24_1.Degree67.Tables
import D5.S3.Analytic.Polynomial.DencilEndpointPackedBatch

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

open private endpointBatch from D5.S3.Analytic.Polynomial.DencilEndpointPackedReplay
open private tables from D5.S3.Analytic.Polynomial.DencilConjecture24_1.Degree67.Tables

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch_4_checked : endpointBatch 67 8 102 31 = true := by
  dencil_packed_short_batch tables 67 8 102 31

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
