# Barry's Conjecture 38 on Sprugnoli production

## Abstract

Barry's two-striped production with even stripe sum forces the Sprugnoli column form.

Barry's journal article defines the Sprugnoli set in Definition 3 on page 5, displays its production matrix in (10) on page 20, and states the sufficiency conjecture on page 27. All indices start at zero. Let K be an arbitrary field, let M be a matrix over K, and let A, B and Z be formal power series over K. The notation coeff(n,S) denotes the coefficient of degree n in S.

**Definition 1.1 (Lower triangularity).**

$$\operatorname{LowerTriangular}\left(M\right) \iff \forall n,j: \mathbb{N}, (n < j) \to M\left(n, j\right) = 0$$

*Formalization.* `D5/S1/Recurrence/Algebraic/BarryConjecture38.LowerTriangular` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Paul Barry (2026). *A New Group in the Riordan Family of Matrix Groups: the Sprugnoli Group*. DOI: [10.37236/15613](https://doi.org/10.37236/15613). URL: <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p29/pdf>.

*Commentary.*

Entries strictly above the main diagonal vanish.

**Definition 1.2 (The stripes of equation (10)).**

$$\forall i,j: \mathbb{N}, \operatorname{production}\left(A, B, Z, i, j\right) = \operatorname{ite}\left(j = 0, \operatorname{coeff}\left(i, Z\right), \operatorname{ite}\left(i + 1 < j, 0, \operatorname{coeff}\left(i + 1 - j, \operatorname{ite}\left(\operatorname{mod}\left(j, 2\right) = 1, A, B\right)\right)\right)\right)$$

*Formalization.* `D5/S1/Recurrence/Algebraic/BarryConjecture38.production` (`✓ std3`).

*Citation.* Paul Barry (2026). *A New Group in the Riordan Family of Matrix Groups: the Sprugnoli Group*. DOI: [10.37236/15613](https://doi.org/10.37236/15613). URL: <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p29/pdf>.

*Commentary.*

The zeroth column uses Z. For positive columns the A stripe occupies odd column indices, and the B stripe occupies even column indices. In particular the B stripe begins at row one in column two. Subtraction is in the natural numbers.

**Definition 1.3 (Production and the shifted matrix).**

$$\operatorname{FollowsProduction}\left(M, A, B, Z\right) \iff \forall n,j: \mathbb{N}, M\left(n + 1, j\right) = \sum_{0 \le i \le n} (M\left(n, i\right) \cdot \operatorname{production}\left(A, B, Z, i, j\right))$$

*Formalization.* `D5/S1/Recurrence/Algebraic/BarryConjecture38.FollowsProduction` (`✓ std3`).

*Citation.* Paul Barry (2026). *A New Group in the Riordan Family of Matrix Groups: the Sprugnoli Group*. DOI: [10.37236/15613](https://doi.org/10.37236/15613). URL: <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p29/pdf>.

*Commentary.*

The source defines P as the inverse of M times M with row zero deleted. Multiplying by M gives the displayed row recurrence. The sum stops at n because row n of M vanishes beyond column n.

**Definition 1.4 (The column representation in Definition 3).**

$$\operatorname{IsSprugnoli}\left(M\right) \iff \exists g,f_{1},f_{2}: K[[x]], \operatorname{coeff}\left(0, g\right) \ne 0 \land (\operatorname{coeff}\left(0, f_{1}\right) = 0) \land (\operatorname{coeff}\left(1, f_{1}\right) \ne 0) \land (\operatorname{coeff}\left(0, f_{2}\right) = 0) \land (\operatorname{coeff}\left(1, f_{2}\right) \ne 0) \land (\forall r: \mathbb{N}, \operatorname{coeff}\left(2 \cdot r, f_{2}\right) = 0) \land (\forall n,m: \mathbb{N}, M\left(n, 2 \cdot m\right) = \operatorname{coeff}\left(n, g \cdot (x \cdot f_{2})^{m}\right)) \land (\forall n,m: \mathbb{N}, M\left(n, 2 \cdot m + 1\right) = \operatorname{coeff}\left(n, g \cdot f_{1} \cdot (x \cdot f_{2})^{m}\right))$$

*Formalization.* `D5/S1/Recurrence/Algebraic/BarryConjecture38.IsSprugnoli` (`✓ std3`).

*Citation.* Paul Barry (2026). *A New Group in the Riordan Family of Matrix Groups: the Sprugnoli Group*. DOI: [10.37236/15613](https://doi.org/10.37236/15613). URL: <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p29/pdf>.

*Commentary.*

The constant coefficient of g is nonzero. Both f₁ and f₂ have order one, and f₂ has zero coefficients in every even degree.

**Theorem 1.5 (Conjecture 38).**

$$\forall \operatorname{Field}\left(K\right), \forall M: \mathbb{N} \to \mathbb{N} \to K, \forall A,B,Z: K[[x]], (\operatorname{LowerTriangular}\left(M\right) \land (\exists N: \mathbb{N} \to \mathbb{N} \to K, \forall n,j: \mathbb{N}, \sum_{0 \le i \le n} (M\left(n, i\right) \cdot N\left(i, j\right)) = \operatorname{ite}\left(n = j, 1, 0\right)) \land (\operatorname{FollowsProduction}\left(M, A, B, Z\right)) \land (\forall r: \mathbb{N}, \operatorname{coeff}\left(2 \cdot r + 1, A + B\right) = 0)) \to \operatorname{IsSprugnoli}\left(M\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Algebraic/BarryConjecture38.result` (`✓ std3`). ∎

*Resolves.* `Problems/barry-2026-sprugnoli-production-conjecture-38` (proved) by `D5/S1/Recurrence/Algebraic/BarryConjecture38.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"barry-2026-sprugnoli-production-conjecture-38","declaration_gid":"D5/S1/Recurrence/Algebraic/BarryConjecture38.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Paul Barry (2026). *A New Group in the Riordan Family of Matrix Groups: the Sprugnoli Group*. DOI: [10.37236/15613](https://doi.org/10.37236/15613). URL: <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p29/pdf>.

*Commentary.*

The right-inverse identity gives a nonzero diagonal. The first two diagonal production equations then give nonzero constant terms of A and B. Write Aₑ and Aₒ for the series of even and odd coefficients, and similarly for B and Z. The even sum assumption gives Bₒ = −Aₒ. Let V be the compositional inverse of t divided by Aₑ(t)Bₑ(t) + tAₒ(t)². With H = V(x²), the identity H = x²(Aₑ(H)Bₑ(H) + H Aₒ(H)²) constructs the even column ratio with quadratic coefficient A(0)B(0). Put R = xAₑ(H)/(1 − xAₒ(H)) and G = M(0,0)/(1 − x(Zₑ(H) + R Zₒ(H))). The denominators are units. The resulting identities for H, R and G make the columns GHᵐ and GRHᵐ satisfy the finite row recurrence. The first row agrees with M, so induction identifies every row. The witnesses are G, R and the coefficient shift H/x. This construction works in characteristic two.

## References

- Truth anchor: `D5/S1/Recurrence/Algebraic/BarryConjecture38.FollowsProduction`
- Truth anchor: `D5/S1/Recurrence/Algebraic/BarryConjecture38.IsSprugnoli`
- Truth anchor: `D5/S1/Recurrence/Algebraic/BarryConjecture38.LowerTriangular`
- Truth anchor: `D5/S1/Recurrence/Algebraic/BarryConjecture38.production`
- Truth anchor: `D5/S1/Recurrence/Algebraic/BarryConjecture38.result`
