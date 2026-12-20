# Sun’s Conjecture 4.3(ii) on right triangles

## Abstract

Every prime above 31 admits a right triangle with nonzero square perimeter and area residues.

**Theorem 1.1 (Right triangles with square perimeter and area residues).**

Lean statement: `D5/S3/Arith/CharacterSums/SunConjecture43ii.exists_pythagorean_triangle`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CharacterSums/SunConjecture43ii.exists_pythagorean_triangle` (`✓ std3`). ∎

*Resolves.* `Problems/sun-2015-conjecture-4-3-ii` (proved) by `D5/S3/Arith/CharacterSums/SunConjecture43ii.exists_pythagorean_triangle`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"sun-2015-conjecture-4-3-ii","declaration_gid":"D5/S3/Arith/CharacterSums/SunConjecture43ii.exists_pythagorean_triangle","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Zhi-Wei Sun (2019). *New observations on primitive roots modulo primes*. DOI: [10.48550/arXiv.1405.0290](https://doi.org/10.48550/arXiv.1405.0290). URL: <https://arxiv.org/pdf/1405.0290v5#page=15>.

*Commentary.*

For each prime p > 31 there are natural numbers 0 < a < b < c < p with a² + b² = c². The same triangle has c ≤ 41. Its perimeter a + b + c and area ab/2 are both nonzero squares in ℤ/pℤ. The area is computed in the naturals before reduction, and the theorem gives the exact identity 2(ab/2) = ab.

For p > 41, write χ for the Legendre character. If χ(6) = 1, use (6, 8, 10), whose perimeter and area both equal 24 = 2² · 6. If χ(30) = 1, use (5, 12, 13), whose perimeter and area both equal 30.

In the remaining case χ(6) = χ(30) = −1, so multiplicativity gives χ(5) = 1. When χ(2) = 1, the triangle (9, 40, 41) has perimeter 90 = 3² · 2 · 5 and area 180 = 6² · 5. When χ(2) = −1, we have χ(3) = 1. Then (16, 30, 34) has perimeter 80 = 4² · 5 and area 240 = 4² · 3 · 5.

The other primes in range are 37 and 41. At 37, the triangle (5, 12, 13) has both readings equal to 30 ≡ 17². At 41, the triangle (12, 35, 37) has perimeter 84 ≡ 17² and area 210 ≡ 13². These cases cover the range of Sun’s Conjecture 4.3(ii).

## References

- Truth anchor: `D5/S3/Arith/CharacterSums/SunConjecture43ii.exists_pythagorean_triangle`
