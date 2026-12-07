/- GID: D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree69/Tables
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilEndpointFinite67To75.odd_endpoint_minimum_67_to_75; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree69.degree_69_checked
   digest: Share the checked degree-69 coefficient and Bernstein tables. -/
import D5.S3.Analytic.Polynomial.DencilEndpointPackedReplay

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree69

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def tables : PackedEndpointTables 69 := by
  dencil_packed_tables 69

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree69
