# The Rotation of an Integer Quaternion Is Integral at Two

## Abstract

Integer quaternion rotations are integral at two.

Let a, b, c and d be integers and N = a² + b² + c² + d². The rotation v ↦ q v q⁻¹ of q = a + b i + c j + d k, multiplied by N, has the integer numerators a² + b² - c² - d², a² - b² + c² - d² and a² - b² - c² + d² on the diagonal and 2(bc - ad), 2(bd + ac), 2(bc + ad), 2(cd - ab), 2(bd - ac) and 2(cd + ab) off it. The source is https://github.com/the-omega-institute/trureturing-books/issues/10592 , where a rotation with rational entries describes a gate and the power of two in the denominators of Pauli expectations is conserved by the gates.

**Theorem 1.1 (Eight forces even components).**

Lean statement: `D5/S3/Geometry/Rotations/QuaternionRotationTwoIntegrality.two_dvd_of_eight_dvd_normSq`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/QuaternionRotationTwoIntegrality.two_dvd_of_eight_dvd_normSq` (`✓ std3`). ∎

*Citation.* Lee M. Goswick, Emil W. Kiss, Gábor Moussong, Nándor Simányi (2012). *Sums of squares and orthogonal integral vectors*. DOI: [10.1016/j.jnt.2011.07.001](https://doi.org/10.1016/j.jnt.2011.07.001). URL: <https://arxiv.org/abs/0806.3943v2>.

*Commentary.*

If 8 divides N, then a, b, c and d are all even. Hence, when the components are not all even, the power of two dividing N is 1, 2 or 4. The proof uses that squares are 0 or 1 modulo 4 according to parity, so 4 | N forces one common parity, and that odd squares are 1 modulo 8, so four odd components give N ≡ 4 modulo 8. The modulus 8 cannot be lowered to 4: a = b = c = d = 1 gives N = 4 with all components odd. This is Lemma 3.4 of Goswick, Kiss, Moussong and Simányi (J. Number Theory 132 (2012) 37–53; arXiv:0806.3943v2, p. 8), stated there for primitive quaternions; scaling by an odd integer gives the general form.

**Theorem 1.2 (Integrality at two, row by row).**

Lean statement: `D5/S3/Geometry/Rotations/QuaternionRotationTwoIntegrality.two_pow_dvd_normSq_iff_row`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/QuaternionRotationTwoIntegrality.two_pow_dvd_normSq_iff_row` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lee M. Goswick, Emil W. Kiss, Gábor Moussong, Nándor Simányi (2012). *Sums of squares and orthogonal integral vectors*. DOI: [10.1016/j.jnt.2011.07.001](https://doi.org/10.1016/j.jnt.2011.07.001). URL: <https://arxiv.org/abs/0806.3943v2>.

*Commentary.*

For every natural number k and every row index i, 2^k divides N if and only if 2^k divides the three numerators in row i. So the power of two in N equals the least power of two among the numerators of any single row, and every entry of the rotation matrix has an odd denominator in lowest terms. In particular, N ≡ 2 modulo 4 makes the three diagonal numerators even, and N ≡ 4 modulo 8 makes all nine numerators divisible by 4. The forward direction is a descent: the cases k = 1 and k = 2 follow from the parity argument above, and for k ≥ 3 the previous result halves all four components, which divides N and every numerator by 4. The converse holds because the squares of the three numerators in each row sum to N². No diagonal version holds: a = b = c = d = 1 gives N = 4 and three zero diagonal numerators. The prime 2 cannot be replaced by an odd prime: a = b = c = 1, d = 0 gives N = 3 and the first diagonal numerator 1. Goswick, Kiss, Moussong and Simányi prove the primitive case: E(β) divided by the power of two in N(β) is primitive with one odd entry in each row and column (arXiv:0806.3943v2, Theorem 3.3 and Lemma 3.5). This module states it for all integers and row by row.

**Theorem 1.3 (Integrality at two, column by column).**

Lean statement: `D5/S3/Geometry/Rotations/QuaternionRotationTwoIntegrality.two_pow_dvd_normSq_iff_col`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/QuaternionRotationTwoIntegrality.two_pow_dvd_normSq_iff_col` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lee M. Goswick, Emil W. Kiss, Gábor Moussong, Nándor Simányi (2012). *Sums of squares and orthogonal integral vectors*. DOI: [10.1016/j.jnt.2011.07.001](https://doi.org/10.1016/j.jnt.2011.07.001). URL: <https://arxiv.org/abs/0806.3943v2>.

*Commentary.*

For every natural number k and every column index j, 2^k divides N if and only if 2^k divides the three numerators in column j. The forward direction is the same descent as for rows, and the converse holds because the squares of the three numerators in each column also sum to N². Together with the row version, this gives the equivalence with divisibility of all nine numerators.

## References

- Truth anchor: `D5/S3/Geometry/Rotations/QuaternionRotationTwoIntegrality.two_dvd_of_eight_dvd_normSq`
- Truth anchor: `D5/S3/Geometry/Rotations/QuaternionRotationTwoIntegrality.two_pow_dvd_normSq_iff_col`
- Truth anchor: `D5/S3/Geometry/Rotations/QuaternionRotationTwoIntegrality.two_pow_dvd_normSq_iff_row`
