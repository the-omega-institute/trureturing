# Exact prescribed complementary record fractions

## Abstract

Complementary extreme sequences yield an exact prescribed split on a closed infinite-dimensional code.

**Theorem 1.1 (Infinite-dimensional exact split and optimal coherent recovery).**

Lean statement: `D5/S3/HilbertOperators/BalancedRecordCodes.balanced_record_code`

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/BalancedRecordCodes.balanced_record_code` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given the complementary bounded receiving maps and their opposite weakly null extreme inputs, prescribe a bulk squared norm fraction q strictly between zero and one. A closed code with an infinite orthonormal family realizes squared norm fractions q and one minus q for all code vectors.

Use the earlier complementary code theorem to obtain strictly low and high bulk-expectation subspaces. Finite linear constraints in each infinite-dimensional code have a nonzero kernel, so one can recursively attain orthogonality in both the input space and the bulk output. The exact weighted combination of a low and high unit vector then realizes the desired expectation.

The normalized bulk and record maps are explicit linear isometries. The earlier coherent single-filter criterion provides the two exact contractive decoders and proves their respective positive success probability bounds q and one minus q.

The construction implements an infinite-rank scalar compression of the positive bulk Gram operator. The operator-theoretic antecedent is Li, Poon and Sze, Higher rank numerical ranges and low rank perturbations of quantum channels (2008), Theorem 5.2, DOI 10.1016/j.jmaa.2008.08.016. The coupled standing radiation model supplies the opposite extreme sequences and complementary balance as physical hypotheses.

## References

- Truth anchor: `D5/S3/HilbertOperators/BalancedRecordCodes.balanced_record_code`
- Dependency: [D5/S3/HilbertOperators/ComplementaryRecordCodes](ComplementaryRecordCodes.md)
