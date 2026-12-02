# Additive closure of relative von Neumann regular elements

## Abstract

Sums of two relative units detect when the relative regular elements form a subring.

**Definition 1.1 (Relative invertibility).**

Lean statement: `D5/S3/ArithUnits/SVonNeumannRegular.SUnit`

*Formalization.* `D5/S3/ArithUnits/SVonNeumannRegular.SUnit` (`✓ std3`).

*Citation.* D. Bennis, A. Bouziri, S. D. Kumar, and T. Singh (2026). *On the S-version of some special elements in commutative rings*. DOI: [10.48550/arXiv.2603.18890](https://doi.org/10.48550/arXiv.2603.18890). URL: <https://arxiv.org/abs/2603.18890v1>.

*Commentary.*

An element a of a commutative unital ring is S-invertible if ab belongs to the multiplicative submonoid S for some b in the ring.

**Definition 1.2 (Relative von Neumann regularity).**

Lean statement: `D5/S3/ArithUnits/SVonNeumannRegular.SVNR`

*Formalization.* `D5/S3/ArithUnits/SVonNeumannRegular.SVNR` (`✓ std3`).

*Citation.* D. Bennis, A. Bouziri, S. D. Kumar, and T. Singh (2026). *On the S-version of some special elements in commutative rings*. DOI: [10.48550/arXiv.2603.18890](https://doi.org/10.48550/arXiv.2603.18890). URL: <https://arxiv.org/abs/2603.18890v1>.

*Commentary.*

An element a is S-von Neumann regular if sa = a²x for some s in S and x in the ring.

**Theorem 1.3 (Additive closure criterion).**

Lean statement: `D5/S3/ArithUnits/SVonNeumannRegular.svnr_add_iff_sunit_pair`

*Proof.* Machine-checked in Lean as `D5/S3/ArithUnits/SVonNeumannRegular.svnr_add_iff_sunit_pair` (`✓ std3`). ∎

*Resolves.* `Problems/bennis-etal-2026-problem-2-9` (proved) by `D5/S3/ArithUnits/SVonNeumannRegular.svnr_add_iff_sunit_pair`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"bennis-etal-2026-problem-2-9","declaration_gid":"D5/S3/ArithUnits/SVonNeumannRegular.svnr_add_iff_sunit_pair","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* D. Bennis, A. Bouziri, S. D. Kumar, and T. Singh (2026). *On the S-version of some special elements in commutative rings*. DOI: [10.48550/arXiv.2603.18890](https://doi.org/10.48550/arXiv.2603.18890). URL: <https://arxiv.org/abs/2603.18890v1>.

*Commentary.*

For every commutative unital ring and multiplicative submonoid S, the S-von Neumann regular elements are additively closed exactly when every sum of two S-invertible elements is S-von Neumann regular.

Relative units are regular. For the converse, take regular a and b and choose witnesses d in S, p and q with da = a²p and db = b²q. Set e = ap and f = bq. Then e² = de, f² = df, ea = da and fb = db.

The elements v = a + d − e and z = b + d − f have complementary factors w = ep + d − e and l = fq + d − f with vw = zl = d². Hence the hypothesis supplies r in S and k with r(v + z) = (v + z)²k.

For X = a + b use the multipliers P = e(d − f), Q = (d − e)f and T = ef. They identify X with v, z and v + z respectively after multiplication, and (P + Q + T)X = d²X. Multiplying the resulting square identities by the complementary factors or k gives X²[r(Pw + Ql) + d²Tk] = d⁴rX. The multiplier d⁴r belongs to S.

**Theorem 1.4 (Subring criterion).**

Lean statement: `D5/S3/ArithUnits/SVonNeumannRegular.svnr_subring_iff_sunit_pair`

*Proof.* Machine-checked in Lean as `D5/S3/ArithUnits/SVonNeumannRegular.svnr_subring_iff_sunit_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* D. Bennis, A. Bouziri, S. D. Kumar, and T. Singh (2026). *On the S-version of some special elements in commutative rings*. DOI: [10.48550/arXiv.2603.18890](https://doi.org/10.48550/arXiv.2603.18890). URL: <https://arxiv.org/abs/2603.18890v1>.

*Commentary.*

The regular set contains zero and one and is closed under negation and multiplication. The additive criterion therefore characterizes when this set is the carrier of a unital subring.

## References

- Truth anchor: `D5/S3/ArithUnits/SVonNeumannRegular.SUnit`
- Truth anchor: `D5/S3/ArithUnits/SVonNeumannRegular.SVNR`
- Truth anchor: `D5/S3/ArithUnits/SVonNeumannRegular.svnr_add_iff_sunit_pair`
- Truth anchor: `D5/S3/ArithUnits/SVonNeumannRegular.svnr_subring_iff_sunit_pair`
