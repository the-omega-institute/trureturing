/- GID: D5/S0/Certificates/Combinatorics/UlamAnticodeFiveResult
   generality: I
   mirror-B: D5/B/S0/Certificates/Combinatorics/UlamAnticodeFiveResult
   mirror-E: none(waiver:no-numeric-experiment-declared)
   anchors: []
   utility: none
   digest: The maximum and orbit classification of admissible five-symbol Ulam anticodes. -/

module

public import D5.S0.Certificates.Combinatorics.UlamAnticodeFiveOrbitAction
public import D5.S0.Certificates.Combinatorics.UlamAnticodeFiveRepresentative
public import D5.S0.Certificates.Combinatorics.UlamAnticodeFiveWordBinding

@[expose] public section

set_option autoImplicit false

namespace D5.S0.Certificates.Combinatorics.UlamAnticodeFiveResult

/-- The full classification of maximum admissible five-symbol Ulam anticodes. -/
theorem result : UlamAnticodeFiveCertificate.Result := by
  have hBinding := UlamAnticodeFiveWordBinding.wordBinding
  exact UlamAnticodeFiveOrbitAction.result_of_orbit_bridge hBinding
    (UlamAnticodeFiveRepresentative.target_orbit_bridge hBinding)
    (UlamAnticodeFiveRepresentative.representative_witness hBinding)
    (UlamAnticodeFiveRepresentative.representative_separation hBinding)

end D5.S0.Certificates.Combinatorics.UlamAnticodeFiveResult
