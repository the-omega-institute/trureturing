/- GID: D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree71/Tables
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne.dencil_conjecture_24_1; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree71.degree_71_checked
   digest: Share the checked degree-71 coefficient and Bernstein tables. -/
import D5.S3.Analytic.Polynomial.DencilEndpointPackedReplay

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree71

open private PackedEndpointTables from D5.S3.Analytic.Polynomial.DencilEndpointPackedReplay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def tables : PackedEndpointTables 71 := by
  dencil_packed_tables 71

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree71
