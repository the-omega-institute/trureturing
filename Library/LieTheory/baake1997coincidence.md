---
bibkey: baake1997coincidence
authors: Michael Baake
year: 1997
title: Solution of the coincidence problem in dimensions d ≤ 4
doi: 10.1007/978-94-015-8784-6_2
url: https://arxiv.org/abs/math/0605222
claim: Primitive integer quaternions parametrise SO(3,Q) by q ↦ R(q), each rotation being obtained from exactly two of them, and the least common denominator of the entries of R(q) is the odd part of the norm of q, the power of two in the norm being 1, 2 or 4.
strata_touched:
  - D5/S3/Geometry/Rotations/RationalAxisProducts/ProjectiveQuaternions.primitive_representative
  - D5/S3/Geometry/Rotations/RationalAxisProducts/RotationIsomorphism.rot_isomorphism
  - D5/S3/Geometry/Rotations/RationalAxisProducts/Denominators.lcd_rotOf
license: citation-only
triage: anchor
---

# Solution of the coincidence problem in dimensions d ≤ 4

## Verified locator

The chapter appeared in *The Mathematics of Long-Range Aperiodic Order*, ed. R. V. Moody, Kluwer (1997), pp. 9–44, DOI 10.1007/978-94-015-8784-6_2. The locators below were read in the preprint [arXiv:math/0605222v1](https://arxiv.org/abs/math/0605222), dated 9 May 2006. The page and result numbers of the printed chapter were not compared.

- Equation (3.13), p. 11, gives the matrix R(q) of the rotation belonging to a nonzero quaternion q = (κ, λ, μ, ν). It is the matrix of x ↦ q x q⁻¹ on pure quaternions.
- The paragraph before Proposition 3.2, p. 11, calls an integer quaternion with coprime coordinates primitive and states that the primitive quaternions parametrise the whole group SO(3,Q), each element being obtained exactly twice because R(q) = R(-q).
- Proposition 3.2, p. 11, states that the denominator of R(q) is |q|²/2^ℓ for primitive q, where ℓ is the largest integer with 2^ℓ dividing |q|².
- The remark after it, p. 12, states that only the exponents ℓ = 0, 1, 2 occur and refers to Hurwitz (1919).

## Relation to the D5 statements

`primitive_representative` and `rot_isomorphism` together state the parametrisation. `lcd_rotOf` states Proposition 3.2 with the remark. The source does not discuss products of rotations about the coordinate axes.
