# Positive expansivity of odd polynomial composition on Schwartz space

## Abstract

The norm of index one already detects positive topological expansivity.

**Definition 1.1 (The polynomial composition operator).**

Lean statement: `D5/S3/Analysis/ArizaSchwartzExpansivity.polynomialCompCLM`

*Formalization.* `D5/S3/Analysis/ArizaSchwartzExpansivity.polynomialCompCLM` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Héctor Ariza (2026). *Positive topological expansivity and shadowing on S(R)*. DOI: [10.48550/arXiv.2612.27181](https://doi.org/10.48550/arXiv.2612.27181). URL: <https://arxiv.org/html/2612.27181v1#S6.I1.i1>.

*Commentary.*

For a real polynomial P of degree greater than one, evaluation has temperate growth. The ratio of |P(x)| to |x| tends to infinity at both ends, giving a uniform bound |x| ≤ C(1 + |P(x)|). Mathlib's SchwartzMap.compCLM gives the continuous linear map sending f to f composed with P.

**Definition 1.2 (Ariza's weighted Schwartz norm).**

Lean statement: `D5/S3/Analysis/ArizaSchwartzExpansivity.arizaNorm`

*Formalization.* `D5/S3/Analysis/ArizaSchwartzExpansivity.arizaNorm` (`✓ std3`).

*Citation.* Héctor Ariza (2026). *Positive topological expansivity and shadowing on S(R)*. DOI: [10.48550/arXiv.2612.27181](https://doi.org/10.48550/arXiv.2612.27181). URL: <https://arxiv.org/html/2612.27181v1#S6.I1.i1>.

*Commentary.*

Equation (2.1) takes the maximum, over derivative orders j from zero through m, of the supremum over real x of (1 + |x|) to the power m times the norm of the jth derivative. The standard Schwartz seminorms bound each weighted expression.

**Theorem 1.3 (Ariza's question on odd polynomials).**

Lean statement: `D5/S3/Analysis/ArizaSchwartzExpansivity.oddPolynomial_positiveExpansivity`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/ArizaSchwartzExpansivity.oddPolynomial_positiveExpansivity` (`✓ std3`). ∎

*Resolves.* `Problems/ariza-2026-odd-polynomial-schwartz-expansivity` (proved) by `D5/S3/Analysis/ArizaSchwartzExpansivity.oddPolynomial_positiveExpansivity`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ariza-2026-odd-polynomial-schwartz-expansivity","declaration_gid":"D5/S3/Analysis/ArizaSchwartzExpansivity.oddPolynomial_positiveExpansivity","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Héctor Ariza (2026). *Positive topological expansivity and shadowing on S(R)*. DOI: [10.48550/arXiv.2612.27181](https://doi.org/10.48550/arXiv.2612.27181). URL: <https://arxiv.org/html/2612.27181v1#S6.I1.i1>.

*Acknowledgement.* Javier Henriquez-Amador and Brian Rojas (2026). *Linear Dynamics of composition operators on Schwartz spaces*. DOI: [10.48550/arXiv.2608.22450](https://doi.org/10.48550/arXiv.2608.22450). URL: <https://arxiv.org/html/2608.22450v1#S4>.

*Commentary.*

For every real polynomial of odd degree at least three, each nonzero Schwartz function has an unbounded positive orbit under composition in the norm of index one. For every real threshold, some iterate and some real point already exceed it in unweighted first derivative norm. The theorem applies to real and complex scalars and normed targets.

The square Q of P under composition has odd degree and a positive leading coefficient. Its two tails give surjectivity, and each fibre is finite. The greatest preimage r(y) increases strictly with y by the intermediate value theorem on the right tail of Q. Since |Q(x)| exceeds |x| for large |x|, every backward orbit obtained by iterating r stays bounded. The orbit is monotone, with either direction allowed, and continuity of Q makes its limit a fixed point.

A uniform derivative bound would bound the difference between the function at y and at the fixed-point limit by a constant times the distance from the backward iterate to its limit. Every value of the function would then occur at one of the finitely many roots of Q−X. Continuity forces a constant function, and Schwartz decay forces that constant to be zero. The even iterates of P suffice, since they are precisely the iterates of Q.

Henriquez-Amador and Rojas use a monotone inverse trajectory for invertible symbols under their derivative hypothesis in Theorem 7(1). The greatest-preimage construction handles polynomial symbols with multiple preimages.

## References

- Truth anchor: `D5/S3/Analysis/ArizaSchwartzExpansivity.arizaNorm`
- Truth anchor: `D5/S3/Analysis/ArizaSchwartzExpansivity.oddPolynomial_positiveExpansivity`
- Truth anchor: `D5/S3/Analysis/ArizaSchwartzExpansivity.polynomialCompCLM`
