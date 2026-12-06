/- GID: D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree73/Tables
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne.dencil_conjecture_24_1; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree73.degree_73_checked
   digest: Share the checked degree-73 coefficient and Bernstein tables. -/
import D5.S3.Analytic.Polynomial.DencilEndpointPackedReplay

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree73

open private PackedEndpointTables from D5.S3.Analytic.Polynomial.DencilEndpointPackedReplay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def tables : PackedEndpointTables 73 := by
  dencil_packed_tables 73

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree73
