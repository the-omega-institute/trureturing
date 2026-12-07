# A counterexample to Booth and Vraciu's determinant degree formula

## Abstract

A nonzero 83rd forward difference contradicts the predicted determinant degree of 82.

**Definition 1.1 (Polynomial matrix).**

$$\operatorname{paperMatrix}\left(K, L, a, \varepsilon\right): \operatorname{Matrix}\left(\operatorname{Fin}\left(2 \cdot L\right), \operatorname{Fin}\left(2 \cdot L\right), \mathbb{Q}[X]\right)$$

*Formalization.* `D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation.paperMatrix` (`✓ std3`).

*Citation.* Matthew Davidson Booth and Adela Vraciu (2026). *A family of matrices detecting the weak Lefschetz property for monomial almost complete intersections in three variables*. DOI: [10.48550/arXiv.2612.00554](https://doi.org/10.48550/arXiv.2612.00554). URL: <https://arxiv.org/abs/2612.00554v1>.

*Commentary.*

Equations (10) and (11) use one-based integer indices i and j, obtained by adding one to the underlying Fin values. Write B(t,k) for the falling factorial of t of order k divided by k!, with B(t,k)=0 for k<0. Here a denotes the paper's a₃. For j≤2L−a the entries are B(t,i−j+K) when i≤L and B(t,j−i+L−K) when i>L. For j>2L−a put ℓ=j−(2L−a+1). The entries are (−1)^(L−K+i−ℓ) B(t+L−i+ℓ,a−1) when i≤L and (−1)^(i−K−ℓ+ε) B(2L−i+ℓ,a−1) when i>L.

**Definition 1.2 (Determinant polynomial).**

$$\operatorname{determinantPolynomial}\left(K, L, a, \varepsilon\right) = \operatorname{det}\left(\operatorname{paperMatrix}\left(K, L, a, \varepsilon\right)\right)$$

*Formalization.* `D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation.determinantPolynomial` (`✓ std3`).

*Citation.* Matthew Davidson Booth and Adela Vraciu (2026). *A family of matrices detecting the weak Lefschetz property for monomial almost complete intersections in three variables*. DOI: [10.48550/arXiv.2612.00554](https://doi.org/10.48550/arXiv.2612.00554). URL: <https://arxiv.org/abs/2612.00554v1>.

*Commentary.*

With K, L, a and ε natural, take the determinant of `D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation.paperMatrix` over the rational polynomial ring.

**Definition 1.3 (Predicted natural degree).**

$$\operatorname{predictedDegree}\left(K, L, a\right) = \operatorname{toNat}\left(L^{2} - a \cdot (L - K) + \operatorname{max}\left(0, L - K - K + 2 \cdot a - 3\right)\right)$$

*Formalization.* `D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation.predictedDegree` (`✓ std3`).

*Citation.* Matthew Davidson Booth and Adela Vraciu (2026). *A family of matrices detecting the weak Lefschetz property for monomial almost complete intersections in three variables*. DOI: [10.48550/arXiv.2612.00554](https://doi.org/10.48550/arXiv.2612.00554). URL: <https://arxiv.org/abs/2612.00554v1>.

*Commentary.*

Conjecture 3.7 takes δ=L−K. For natural inputs K, L and a, all arithmetic inside toNat uses integer casts. At the witness (K,L,a,ε)=(5,10,5,0), the predicted degree is 100−25+7=82.

**Definition 1.4 (Conjecture 3.7).**

$$\operatorname{claim} \iff (\forall K, L, a, \varepsilon: \mathbb{N}, 1 \le K \to 1 \le a \to K + a \le L \to L \le 2 \cdot K \to \varepsilon \le 1 \to \operatorname{natDegree}\left(\operatorname{determinantPolynomial}\left(K, L, a, \varepsilon\right)\right) = \operatorname{predictedDegree}\left(K, L, a\right))$$

*Formalization.* `D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation.claim` (`✓ std3`).

*Citation.* Matthew Davidson Booth and Adela Vraciu (2026). *A family of matrices detecting the weak Lefschetz property for monomial almost complete intersections in three variables*. DOI: [10.48550/arXiv.2612.00554](https://doi.org/10.48550/arXiv.2612.00554). URL: <https://arxiv.org/abs/2612.00554v1>.

*Commentary.*

The natural inputs and the five hypotheses give the range of Equation (12) and the two allowed parities. The degree in Lean is Polynomial.natDegree.

**Theorem 1.5 (Conjecture 3.7 is false).**

$$\neg (\forall K, L, a, \varepsilon: \mathbb{N}, 1 \le K \to 1 \le a \to K + a \le L \to L \le 2 \cdot K \to \varepsilon \le 1 \to \operatorname{natDegree}\left(\operatorname{determinantPolynomial}\left(K, L, a, \varepsilon\right)\right) = \operatorname{predictedDegree}\left(K, L, a\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/booth-vraciu-2026-determinant-degree` (refuted) by `D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"booth-vraciu-2026-determinant-degree","declaration_gid":"D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Matthew Davidson Booth and Adela Vraciu (2026). *A family of matrices detecting the weak Lefschetz property for monomial almost complete intersections in three variables*. DOI: [10.48550/arXiv.2612.00554](https://doi.org/10.48550/arXiv.2612.00554). URL: <https://arxiv.org/abs/2612.00554v1>.

*Commentary.*

At each of the integers 0 through 83, the rational polynomial evaluation equals the cast of an integer determinant. Reducing those integer matrices modulo 1000003 preserves their determinants. Row swaps and lower and upper triangular factors certify all 84 reduced determinants. Their signed binomial sum is 375536 modulo 1000003, so the rational 83rd unit forward difference at zero is nonzero.

The 83rd difference of a polynomial of degree at most 82 vanishes. The witness therefore gives degree at least 83. These evaluations concern the polynomial with ε fixed at zero. The exact degree and the other parity are outside the scope of the Lean result.

## References

- Truth anchor: `D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation.claim`
- Truth anchor: `D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation.determinantPolynomial`
- Truth anchor: `D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation.paperMatrix`
- Truth anchor: `D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation.paperMatrix`
- Truth anchor: `D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation.predictedDegree`
- Truth anchor: `D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation.result`
- Dependency: [D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Factors0To17](Factors0To17.md)
- Dependency: [D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Factors18To35](Factors18To35.md)
- Dependency: [D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Factors36To53](Factors36To53.md)
- Dependency: [D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Factors54To71](Factors54To71.md)
- Dependency: [D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Factors72To83](Factors72To83.md)
