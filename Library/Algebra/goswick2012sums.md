---
bibkey: goswick2012sums
authors: Lee M. Goswick, Emil W. Kiss, Gábor Moussong, Nándor Simányi
year: 2012
title: Sums of squares and orthogonal integral vectors
doi: 10.1016/j.jnt.2011.07.001
url: https://arxiv.org/abs/0806.3943v2
claim: For a primitive integer quaternion β, 8 does not divide N(β), and the Euler matrix E(β) divided by the power of two in N(β) is a primitive integral matrix with exactly one odd entry in each row and each column.
strata_touched:
  - D5/S3/Geometry/Rotations/QuaternionRotationTwoIntegrality.two_dvd_of_eight_dvd_normSq
  - D5/S3/Geometry/Rotations/QuaternionRotationTwoIntegrality.two_pow_dvd_normSq_iff_row
  - D5/S3/Geometry/Rotations/QuaternionRotationTwoIntegrality.two_pow_dvd_normSq_iff_col
  - D5/S3/Geometry/Rotations/RationalAxisProducts/PrimeNormFactors.prime_dvd_normSq_iff
license: citation-only
triage: anchor
---

# Sums of squares and orthogonal integral vectors

## Verified locator

The published version is Journal of Number Theory 132(1) (2012), pp. 37–53, DOI 10.1016/j.jnt.2011.07.001. The locators below were read in the preprint [arXiv:0806.3943v2](https://arxiv.org/abs/0806.3943v2), dated 10 August 2011. The published theorem numbers were not compared.

- Theorem 1.1 (p. 2, citing Conway and Smith, *On Quaternions and Octonions*, §3) gives the matrix M(α) of v ↦ α v α⁻¹ for α = m + ni + pj + qk. The Euler matrix is E(α) = N(α) M(α). Its entries are the numerators of `rotNum` with (a, b, c, d) = (m, n, p, q).
- Lemma 2.5 (p. 5) concerns the ring E of quaternions whose four coordinates are all integers or all halves of odd integers. If a prime p divides N(α) but not α, then α = πα′ with N(π) = p, and π is unique up to units on the right. Proposition 2.3 and the paragraph after Theorem 2.4 (p. 5) note that every element of E has a left associate with integer coordinates and that statements on left divisors have mirror images for right divisors.
- Theorem 3.3 (p. 7) says that E(α) is a primitive integral Euler matrix exactly when α is a primitive Lipschitz quaternion of odd norm, or β/√2 with β primitive and N(β) ≡ 2 (mod 4), or β/2 with β primitive and N(β) ≡ 4 (mod 8). Its conclusion (p. 8) adds that each row and each column of E(α) contains exactly one odd entry.
- Lemma 3.4 (p. 8) says that for a primitive Lipschitz quaternion β, N(β) is not divisible by 8; it is 2 modulo 4 exactly when two components are odd, and 4 modulo 8 exactly when all four are odd.
- Lemma 3.5 (p. 8) says that a primitive integral Euler matrix has odd N(α) and exactly one odd entry in each row and each column.

## Relation to the D5 statements

`two_dvd_of_eight_dvd_normSq` is Lemma 3.4 for integer tuples that are not all even. The two forms are equivalent, because multiplying a tuple by an odd integer g multiplies N by the odd square g².

`two_pow_dvd_normSq_iff_row` and `two_pow_dvd_normSq_iff_col` state, for all integers and every k, that 2^k divides N exactly when it divides the three numerators of one chosen row or column. For a primitive β the forward direction follows from Theorem 3.3, since E(β) = 2^ℓ E(β/2^(ℓ/2)) with 2^ℓ the power of two in N(β). The reverse direction follows from the odd entry in each row and column. The paper does not state the result for non-primitive tuples or as a row-by-row equivalence; the D5 module proves that form directly.

`prime_dvd_normSq_iff` is the analogue of Lemma 2.5 for quaternions with integer coordinates: a prime ℓ divides N(z) exactly when z = yπ with N(π) = ℓ, where y and π have integer coordinates. It includes the case in which ℓ divides z. The paper does not state this form.

Michael Baake, "Solution of the coincidence problem in dimensions d ≤ 4", in *The Mathematics of Long-Range Aperiodic Order*, ed. R. V. Moody, Kluwer (1997), pp. 9–44, DOI 10.1007/978-94-015-8784-6_2, arXiv:math/0605222, gives the same matrix as equation (3.13). Proposition 3.2 states that for primitive q the denominator of R(q) is the odd part of |q|². The remark after it notes that only the exponents 0, 1 and 2 occur and attributes this to Hurwitz (1919).
