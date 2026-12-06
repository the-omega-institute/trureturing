/- GID: D5/S3/Analytic/Polynomial/DencilConjecture24_1/Degree71
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilConjecture24_1.dencil_conjecture_24_1; instance=D5/S3/Analytic/Polynomial/DencilConjecture24_1/Degree71.degree_71_checked
   digest: Discharge the degree-71 checker obligation for Dencil Conjecture 24.1. -/
import D5.S3.Analytic.Polynomial.DencilEndpointPackedReplay

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem degree_71_checked : checkEndpointMinimum 71 8 = true := by
  dencil_packed_check 71 8

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
