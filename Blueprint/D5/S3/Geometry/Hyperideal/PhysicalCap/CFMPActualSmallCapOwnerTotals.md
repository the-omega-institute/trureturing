# Actual finite small-cap endpoint certificate

## Abstract

Exact unequal positive cosine caps below two on the original connected 160-cell CFMP carrier.

The 25 cap numerators use denominator 1000000 and the actual protected orbitRows owner order. actualKeys maps each protected (a,b,row) to (a,b,min row); capActualKey looks up the existing literal key at each actual cell. capActual is an explicit finite memo of those values; the actual key equality is separately verified for every protected face-color slot and every cell. endpointWord reconstructs the original selected edge and four transverse edge caps with compPair. floorActual resolves an indexed endpoint row only if its entire five-entry word equals this reconstructed actual word; a mismatch maps to zero, which cannot pass coverage.

endpointFloors is a fixed list of 231 exact integer words and positive milliradian floors. exactEndpointCheck demands word length five, a positive floor below 1500, positive scaled numerator and radicands and positive degree-six Taylor lower numerator, and the exact strict squared inequality n^2 Q^2 < R S P^2. Integer formulas scale cosine numerator and radicands by 1000000^3. The table does not depend on a numerical evaluation of a cosine or pi.

**Theorem 1.1 (Coverage of all 960 actual owner occurrences).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerTotals.literal_occurrence_coverage`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerTotals.literal_occurrence_coverage` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

ownerOccurrences(b,row) traverses each left orbit index t and the actual paired right faceMove b t. The computed occurrenceCount is its length. everyOccurrenceCovered checks that every floor in ownerFloorWord is positive. floorActual is zero unless the indexed table entry has the entire actual reconstructed endpoint word, so a missing or mismatched row cannot pass.

**Theorem 1.2 (Exact literal owner floor sums).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerTotals.literal_owner_sums`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerTotals.literal_owner_sums` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sum the actual ownerFloorWord, not a separately supplied row count. All 25 sums are evaluated in original orbitRows order.

**Theorem 1.3 (Uniform derived 6512 milliradian margin and strict rational full-turn excess).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerTotals.literal_target_margin`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerTotals.literal_target_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

targetMarginCheck(s) is the conjunction 6512<=s, 45584<=7*s, 44000<7*s. The proof rewrites using the already computed literal_owner_sums before exact integer decision.

The final aggregate imports the actual five verified owner-word groups and uses them to prove occurrence coverage and target totals, not the global continuous theorem. The separate co-volume box proof applies the existing FourCycleEnvelopes.cosine_mixed_comparison and PositiveFlatClassification to those actual words, the Taylor lower angle bound, and strict inward gradient signs. No new native proof of the continuous box-to-metric argument or geometric gluing is asserted. Prior CFMPPhysicalCarrierTransport already establishes ordinary physical full-turn angles and paired-face metric transport on this carrier with larger caps; the new certificate is the quantitative small-box sharpening, not first existence.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerTotals.literal_occurrence_coverage`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerTotals.literal_owner_sums`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerTotals.literal_target_margin`
- Dependency: [D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup0](CFMPActualSmallCapOwnerGroup0.md)
- Dependency: [D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup1](CFMPActualSmallCapOwnerGroup1.md)
- Dependency: [D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup2](CFMPActualSmallCapOwnerGroup2.md)
- Dependency: [D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup3](CFMPActualSmallCapOwnerGroup3.md)
- Dependency: [D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup4](CFMPActualSmallCapOwnerGroup4.md)
