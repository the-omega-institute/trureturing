# How long finitely many levels can decay geometrically

## Abstract

A quantum system with finitely many energy levels can keep an exactly geometric survival probability only for a bounded number of steps.

**Theorem 1.1 (The horizon bound).**

$$\begin{aligned}\forall n,T\in \mathbb{N}, \forall p:\operatorname{Fin}(n)\to \mathbb{R}, \forall z:\operatorname{Fin}(n)\to \mathbb{C}, \forall x\in \mathbb{R},\\(\forall k, 0\leq p(k)) \land \sum_{k} p(k)=1 \land (\forall k, \lvert z(k)\rvert=1) \land\\(\forall t\in \mathbb{N}, 1\leq t\leq T \Rightarrow \lvert \sum_{k} p(k)z(k)^{t}\rvert^{2}=x^{t}) \land 0\leq x \Rightarrow\\(\sum_{k} p(k)^{2}) (1+\frac{T(1-x)}{1+x})\leq 1 \land T(1-x)\leq (n-1)(1+x)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/GeometricSurvivalLevels.horizon_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A state with weights p(k) on n eigenvectors, whose eigenvalues z(k) have modulus one, returns to itself after t steps with amplitude a(t), the sum of p(k)z(k)^t. The hypotheses say that the return probability |a(t)|^2 equals x^t for every t from 1 to T. Weights may vanish and eigenvalues may coincide.

The matrix with entries x^|i-j|, for i and j from 0 to T, has the entries |a(i-j)|^2. Its quadratic form at a real vector y is the sum over pairs of levels k and l of p(k)p(l) times the squared modulus of the sum of y(j)(z(k)/z(l))^j. The pairs with k = l contribute the sum of p(k)^2 times c^2, where c is the sum of the y(j), and the other pairs contribute nonnegative terms.

Take y(j) = (1 - x)/(1 + x), increased by x/(1 + x) at each of the two ends. A geometric series shows that every row of the matrix has product 1 with y, so the quadratic form equals c, and c = 1 + T(1 - x)/(1 + x). Comparing the two values gives the first inequality. The sum of the p(k)^2 is at least 1/n, which gives the second.

For T at least 1 the condition that x is nonnegative follows from the survival law. For T = 0 the first inequality always holds and the second holds when x is at least -1; it can fail below that, as n = 2 and x = -2 show.

**Theorem 1.2 (A matrix that forces many levels).**

$$\begin{aligned}\forall n,T\in \mathbb{N}, \forall p:\operatorname{Fin}(n)\to \mathbb{R}, \forall z:\operatorname{Fin}(n)\to \mathbb{C}, \forall x\in \mathbb{R},\\(\forall k, 0\leq p(k)) \land \sum_{k} p(k)=1 \land (\forall k, \lvert z(k)\rvert=1) \land\\(\forall t\in \mathbb{N}, 1\leq t\leq T \Rightarrow \lvert \sum_{k} p(k)z(k)^{t}\rvert^{2}=x^{t}) \land \operatorname{PosDef}(M(x,T)) \Rightarrow\\T+1\leq n\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/GeometricSurvivalLevels.levels_of_comparisonMatrix_posDef` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here M(x,T) is the real matrix with rows and columns 0 to T, with diagonal entries 1 and off-diagonal entries -(√x)^|i-j|. For negative x the square root is read as 0. A negative x is possible only for T = 0, since the law at t = 1 makes x a squared modulus, so for negative x and T at least 1 the statement is empty.

If n is at most T, there is a nonzero complex vector v such that the sum of v(j)z(k)^j vanishes for every level k. Then the quadratic form of the moment matrix at v is zero. Its diagonal entries are 1 and its other entries have modulus (√x)^|i-j|, so the form is at least the quadratic form of M(x,T) at the vector of moduli |v(j)|, which is positive. This is a contradiction.

**Theorem 1.3 (Where the matrix criterion applies at all times).**

$$\forall x\in \mathbb{R}, ((\forall T\in \mathbb{N}, \operatorname{PosDef}(M(x,T))) \Leftrightarrow x\leq \frac{1}{9})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/GeometricSurvivalLevels.comparisonMatrix_posDef_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write r = √x. The entries of row i outside the diagonal have absolute values with sum (2r - r^(i+1) - r^(T-i+1))/(1 - r) when r is less than 1. For r at most 1/3 this is less than 1, so the matrix is strictly diagonally dominant and positive definite.

For r between 1/3 and 1, the sum of all entries, multiplied by 1 - r, is at most (T + 1)(1 - 3r) + 2r/(1 - r). This is negative for large T, so the quadratic form at the all-ones vector is negative. For r at least 1 the matrix with T = 1 already fails.

The square root of a negative number is read as 0, so the matrix is the identity for x at most 0. Together with the preceding theorem, a geometric law with x at most 1/9 through time T needs at least T + 1 levels.

**Theorem 1.4 (Two and three levels).**

$$\begin{aligned}\forall n,T\in \mathbb{N}, \forall p:\operatorname{Fin}(n)\to \mathbb{R}, \forall z:\operatorname{Fin}(n)\to \mathbb{C}, \forall x\in \mathbb{R},\\(\forall k, 0\leq p(k)) \land \sum_{k} p(k)=1 \land (\forall k, \lvert z(k)\rvert=1) \land\\(\forall t\in \mathbb{N}, 1\leq t\leq T \Rightarrow \lvert \sum_{k} p(k)z(k)^{t}\rvert^{2}=x^{t}) \land x\neq 1 \Rightarrow\\(n\leq 2 \Rightarrow T\leq 2) \land (n\leq 3 \Rightarrow T\leq 4)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/GeometricSurvivalLevels.horizon_of_few_levels` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Levels of weight zero may be added, so assume three levels. Let y(1), y(2), y(3) be the cosines of the three phase differences and w(1), w(2), w(3) twice the products of the corresponding weights. Each |a(t)|^2 is a constant plus the sum of w(k) times the Chebyshev polynomial of degree t at y(k). Hence the moments m(j), the sums of w(k)(1 - y(k))y(k)^j, are fixed polynomials in x for j up to T - 1.

With two levels only one product is nonzero, so m(0)m(2) = m(1)^2. For T at least 3 this reads (x - 1)^2(x + 1) = 0, which is impossible for nonnegative x different from 1.

With three levels the phase differences add up to zero, so 1 - y(1)^2 - y(2)^2 - y(3)^2 + 2y(1)y(2)y(3) = 0. For T at least 5 there are also two Vieta relations among m(0) to m(4). Eliminating the second and third elementary symmetric functions of the y(k) leaves, for their sum e, the equation 4e^2 + (6 - 2x)e + x^2 - x + 2 = 0. Its discriminant is 4(1 + x)(1 - 3x), so x is at most 1/3. The horizon bound with n = 3 and T at least 5 requires x to be at least 3/7. This is a contradiction.

The value x = 1 must be excluded, since one stationary level keeps the law with x = 1 forever.

## References

- Truth anchor: `D5/S3/Quantum/Decoherence/GeometricSurvivalLevels.comparisonMatrix_posDef_iff`
- Truth anchor: `D5/S3/Quantum/Decoherence/GeometricSurvivalLevels.horizon_bound`
- Truth anchor: `D5/S3/Quantum/Decoherence/GeometricSurvivalLevels.horizon_of_few_levels`
- Truth anchor: `D5/S3/Quantum/Decoherence/GeometricSurvivalLevels.levels_of_comparisonMatrix_posDef`
- Dependency: [D5/S3/Quantum/Entanglement/ChoiKiemKye/ConstructionReduction](../Entanglement/ChoiKiemKye/ConstructionReduction.md)
