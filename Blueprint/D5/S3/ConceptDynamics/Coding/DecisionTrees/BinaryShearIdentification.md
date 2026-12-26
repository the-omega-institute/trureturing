# Identification of Binary Translations and Elementary Shears

## Abstract

Fixed-sample recovery and the sharp deterministic query budget for translations with an optional elementary coordinate addition over the binary field.

**Definition 1.1 (Promised maps).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/BinaryShearIdentification.evaluate`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/BinaryShearIdentification.evaluate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A map adds an arbitrary binary translation to the input. Optionally it also adds one source coordinate to a different target coordinate.

**Theorem 1.2 (Recovery at a specified input).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/BinaryShearIdentification.fixed_output_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/BinaryShearIdentification.fixed_output_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the coordinate set be finite with at least three elements, and let the fixed sample contain a reference point. An input has a recoverable output exactly when it respects all sample-constant coordinates and all sample-constant pairwise exclusive-or values.

Normalize evaluations by the reference point. At each output coordinate, the possible extra terms are zero or one normalized input coordinate. Agreement on the sample equates their binary columns. Conversely any pair of possible terms can be compared at a common target outside the two sources. Translations make them agree at the reference point.

**Theorem 1.3 (Whole-map recovery from fixed observations).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/BinaryShearIdentification.fixed_identifiability_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/BinaryShearIdentification.fixed_identifiability_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a finite coordinate set with at least three elements, a fixed sample containing a reference point identifies the whole map exactly when each coordinate column varies and each distinct pair has a varying exclusive-or column. Equivalently the columns normalized by the reference observation are all nonzero and pairwise distinct.

**Theorem 1.4 (Exact fixed and adaptive budgets).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/BinaryShearIdentification.sharp_budget`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/BinaryShearIdentification.sharp_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a finite coordinate set with at least three elements, a natural-number budget m suffices for fixed or deterministic adaptive identification precisely when the number of coordinates is strictly less than 2 raised to the power (m − 1), with natural subtraction. The adaptive budget bounds the actual transcript length for each promised map.

For the upper bound use a reference query and assign distinct binary codewords to zero and to the source coordinates. Normalize by the codeword for zero and query one row per code position.

For the lower bound choose the response at the first query to equal that input. For each fixed target, the remaining candidates include the identity and one map for each other source, with its translation adjusted at the first query. Their answers at every subsequent query have at most two values. After the second query, split all source labels and the identity label by the observed normalized bit. For each target and each bit class, deleting that target's source label leaves a branch whose capacity is the power of two for the remaining queries. A class with a source outside it has full capacity bound without any deletion. If a class contains every source, the other class has at most the identity label, and the first class still loses only one label for any fixed target. These bounds together give the claimed strict threshold for at least three coordinates.

With two coordinates, the queries 00 and 11 identify the map in two reads. The first answer is the translation, and after removing it the second answer is 11, 01, or 10 according to the shear. Thus the map is known even though the pairwise exclusive-or is constant on these queries. The zero-query case cannot identify the promised family on any carrier covered by the theorem.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/BinaryShearIdentification.evaluate`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/BinaryShearIdentification.fixed_identifiability_iff`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/BinaryShearIdentification.fixed_output_iff`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/BinaryShearIdentification.sharp_budget`
- Dependency: [D5/S3/ConceptDynamics/Experiment/PassiveAdaptiveTranscriptUpperBound](../../Experiment/PassiveAdaptiveTranscriptUpperBound.md)
- Dependency: [D5/S3/ConceptDynamics/Restoration/TargetRecoveryCriterion](../../Restoration/TargetRecoveryCriterion.md)
