# Prescribing the multiplicities of minimum insertion degrees

## Abstract

Every finite list of higher insertion degrees can prescribe the exact number of exceptional words.

Write a for true and b for false. The minimum of an output word is its first positive insertion stage over every host and all decompositions, including those with empty factors. A degree can appear several times in the list because different output words may have the same minimum.

**Theorem 1.1 (Exactly the prescribed words need more than one piece).**

$$\forall m \in \mathbb{N},\; \forall N \in \mathbb{N},\; 2 \le m \Rightarrow \left(\forall r \in (Fin\left(N\right) \to \mathbb{N}),\; (\forall t \in Fin\left(N\right),\; (2 \le r\left(t\right) \land r\left(t\right) \le m)) \Rightarrow \left(\exists B \in Set\left(List\left(Bool\right)\right),\; \exists f \in (Fin\left(N\right) \to List\left(Bool\right)),\; (Finite\left(B\right) \land \left(Nonempty\left(B\right) \land \left((\forall v \in B,\; (count\left(true, v\right) + m = 2 \cdot m^{2} + (2 \cdot m + 1) \cdot N \land \left(count\left(false, v\right) = m - 1 \land spectrum\left(replicate\left(m, true\right), v\right) = Icc\left(1, m\right)\right))) \land \left(Injective\left(f\right) \land \left((\forall t \in Fin\left(N\right),\; (count\left(true, f\left(t\right)\right) = 2 \cdot m^{2} + (2 \cdot m + 1) \cdot N \land count\left(false, f\left(t\right)\right) = m - 1)) \land \left((\forall k \in \mathbb{N},\; 0 < k \Rightarrow \left(\forall w \in List\left(Bool\right),\; (w \in fixedDegreeInsertion\left(k, \{replicate\left(m, true\right)\}, B\right) \Leftrightarrow (\left(count\left(true, w\right) = 2 \cdot m^{2} + (2 \cdot m + 1) \cdot N \land count\left(false, w\right) = m - 1\right) \land \left(\forall t \in Fin\left(N\right),\; (w = f\left(t\right) \Rightarrow r\left(t\right) \le k)\right)))\right)) \land \left(ncard\left(fixedDegreeInsertion\left(1, \{replicate\left(m, true\right)\}, B\right)\right) = choose\left(((2 \cdot m^{2} + (2 \cdot m + 1) \cdot N) + m) - 1, m - 1\right) - N \land \left((\forall k \in \mathbb{N},\; 0 < k \Rightarrow ncard\left(\{w \in List\left(Bool\right) \mid w \in fixedDegreeInsertion\left(k + 1, \{replicate\left(m, true\right)\}, B\right) \land \neg (w \in fixedDegreeInsertion\left(k, \{replicate\left(m, true\right)\}, B\right))\}\right) = ncard\left(\{t \in Fin\left(N\right) \mid r\left(t\right) = k + 1\}\right)) \land degrees\left(\{replicate\left(m, true\right)\}, B\right) = insert\left(1, range\left(r\right)\right)\right)\right)\right)\right)\right)\right)\right))\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/PrescribedInsertionMultiplicities.prescribe` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a unary source of length m. Represent a word by the m lengths of its runs of a separated by m−1 copies of b. Zero lengths are allowed. The sum Y of the output lengths is twice the square of m plus the list length N times the spacing 2m+1. Write Icc for the inclusive interval of natural numbers and ncard for finite cardinality.

Place one target for each list position. Start every coordinate at 2m and distribute N units of size 2m+1 between the first two coordinates, moving one unit to the first at each position. Among the possible predecessors of a target, keep exactly one whose difference from the target has the requested number of positive coordinates. Keep all hosts outside these regions.

For any other output delete m letters from a single run. If that host is excluded by a target, the deleted coordinate exceeded the target there, since the two output sums agree. Every other run is long enough for the deletion. Deleting from another run preserves the excess. A second target cannot interfere because each would have its first coordinate within m of that of the output.

The resulting stage equivalence places each exceptional word f(t) first at degree r(t). All remaining words in the prescribed class appear at stage one. Counting weak compositions of Y and removing the N distinct targets gives the exact first-stage count. An empty list removes no words.

**Theorem 1.2 (Finite universality with a unary singleton source).**

$$\forall S \in Set\left(\mathbb{N}\right),\; Finite\left(S\right) \Rightarrow \left(1 \in S \Rightarrow \left((\forall k \in S,\; 0 < k) \Rightarrow \left(\exists m \in \mathbb{N},\; \exists B \in Set\left(List\left(Bool\right)\right),\; (2 \le m \land \left(Finite\left(B\right) \land \left(Nonempty\left(B\right) \land degrees\left(\{replicate\left(m, true\right)\}, B\right) = S\right)\right))\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/PrescribedInsertionMultiplicities.finite_spectra` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

List the elements of the requested set other than one, each once. Choose m at least two and at least every entry. The previous construction realizes the entire set, including the singleton containing one.

## References

- Truth anchor: `D5/S1/Words/PrescribedInsertionMultiplicities.finite_spectra`
- Truth anchor: `D5/S1/Words/PrescribedInsertionMultiplicities.prescribe`
- Dependency: [D5/S1/Words/HughesDegreeErasure](HughesDegreeErasure.md)
- Dependency: [D5/S1/Words/UniversalInsertionSpectrum](UniversalInsertionSpectrum.md)
