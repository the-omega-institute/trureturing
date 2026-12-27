# Actual finite small-cap endpoint certificate

## Abstract

Exact unequal positive cosine caps below two on the original connected 160-cell CFMP carrier.

The 25 cap numerators use denominator 1000000 and the actual protected orbitRows owner order. actualKeys maps each protected (a,b,row) to (a,b,min row); capActualKey looks up the existing literal key at each actual cell. capActual is an explicit finite memo of those values; the actual key equality is separately verified for every protected face-color slot and every cell. endpointWord reconstructs the original selected edge and four transverse edge caps with compPair. floorActual resolves an indexed endpoint row only if its entire five-entry word equals this reconstructed actual word; a mismatch maps to zero, which cannot pass coverage.

endpointFloors is a fixed list of 231 exact integer words and positive milliradian floors. exactEndpointCheck demands word length five, a positive floor below 1500, positive scaled numerator and radicands and positive degree-six Taylor lower numerator, and the exact strict squared inequality n^2 Q^2 < R S P^2. Integer formulas scale cosine numerator and radicands by 1000000^3. The table does not depend on a numerical evaluation of a cosine or pi.

**Theorem 1.1 (Twenty-five exact caps strictly between one and two).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapCertificate.small_caps_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapCertificate.small_caps_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Direct decidable arithmetic checks the complete literal cap list; strictCubeCheck(b) is the conjunction 1000000<b<2000000.

**Theorem 1.2 (Every endpoint row satisfies the rational cosine certificate).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapCertificate.endpoint_table_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapCertificate.endpoint_table_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluate exactEndpointCheck on the complete table using only Int and Nat operations. Every row passes positivity and the strict rational squared comparison.

**Theorem 1.3 (Every cap memo equals the actual protected owner-key lookup).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapCertificate.literal_cap_cache_matches_keys`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapCertificate.literal_cap_cache_matches_keys` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each one of the six protected face-color pairs and every cell in List.range 160, decide capActual(a,b,t)=capActualKey(a,b,t). These finite equalities are split into eight-slot groups and recombined. No supplied cap memo equality is assumed.

The native statements are the exact finite endpoint arithmetic and actual cap cache correspondence, not the global continuous theorem. The separate co-volume box proof applies the existing FourCycleEnvelopes.cosine_mixed_comparison and PositiveFlatClassification to those actual words, the Taylor lower angle bound, and strict inward gradient signs. No new native proof of the continuous box-to-metric argument or geometric gluing is asserted. Prior CFMPPhysicalCarrierTransport already establishes ordinary physical full-turn angles and paired-face metric transport on this carrier with larger caps; the new certificate is the quantitative small-box sharpening, not first existence.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapCertificate.endpoint_table_exact`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapCertificate.literal_cap_cache_matches_keys`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapCertificate.small_caps_strict`
- Dependency: [D5/S3/Geometry/Hyperideal/CFMPConnectedMixedCapObstruction](../CFMPConnectedMixedCapObstruction.md)
