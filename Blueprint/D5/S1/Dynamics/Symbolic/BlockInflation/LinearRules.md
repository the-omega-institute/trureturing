# Linear Rules and the Equation p(x)^b = p(x^b)

## Abstract

Multiplication by a Laurent polynomial p satisfies the scale law at b exactly when the b-th power of p(x) is p(x^b); over a domain this leaves monomials, unless b is a power of the characteristic.

Let the symbols be elements of a commutative ring R. A linear rule of finite range replaces the symbol at v by a fixed combination of the symbols at the cells v - u. Its coefficients are recorded by a Laurent polynomial p in several variables, and b steps of the rule are recorded by the b-th power of p. The sum of a cell and its left neighbour is p = 1 + x.

The question whether such a rule looks the same after an enlargement by b becomes a question about one polynomial: is the b-th power of p(x) equal to p(x^b)? For 1 + x modulo 2 and b = 2 the answer is yes, because the square of 1 + x is 1 + x^2 modulo 2. This is the reason why the triangle of Pascal modulo 2 is self-similar. Over the rational numbers the square of 1 + x has the additional term 2 x, and the answer is no.

**Definition 1.1 (The linear rule of a Laurent polynomial).**

$$\begin{aligned}&\forall G: \operatorname{AddGroup}, \;R: \operatorname{CommRing}, \;p \in R[G], \;f: G \to R, \;v \in G,\\&\quad F_p(f)(v)= \sum _{u \in G}p_u \cdot f(v-u)\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/LinearRules.linearRule` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An element p of R[G] is a finite sum of terms p_u x^u with exponents u in G. For a power of the integers as G these are the Laurent polynomials in several variables. Only finitely many terms of the sum are different from zero, and f may be any function on the lattice. In the theorems below the lattice is the set of all integer vectors with coordinates indexed by any set, finite or infinite.

**Definition 1.2 (The substitution of x^b for x).**

$$\begin{aligned}&\forall G: \operatorname{AddCommMonoid}, \;R: \operatorname{CommRing}, \;b \in \mathbb{N}, \;p \in R[G], \quad p(x^b)= \sum _{u \in G}p_u x^{b \cdot u}\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/LinearRules.dilate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

All exponents are multiplied by b and the coefficients are kept. For b at least 1 on the lattice this is an injective homomorphism of rings.

**Theorem 1.3 (The substitution on a single term).**

$$\begin{aligned}&\forall G: \operatorname{AddCommMonoid}, \;R: \operatorname{CommRing}, \;b \in \mathbb{N}, \;u \in G, \;c \in R, \;p \in R[G],\\&\quad p=c x^u \Rightarrow p(x^b)=c x^{b \cdot u}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/LinearRules.dilate_single` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is the definition read on one term. It is stated because the proofs below, and those modulo a prime power, treat polynomials term by term.

**Theorem 1.4 (The coefficients after the substitution).**

$$\begin{aligned}&\forall G: \operatorname{AddCommMonoid}, \;R: \operatorname{CommRing}, \;b \in \mathbb{N}, \;(\forall v, w \in G, \;b \cdot v=b \cdot w \Rightarrow v=w) \Rightarrow\\&\quad \forall p \in R[G], \;u \in G, \;(p(x^b))_{b \cdot u}=p_u\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/LinearRules.coeff_dilate_nsmul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficient of p(x^b) at the exponent b u is the coefficient of p at u. If two exponents had the same multiple, their coefficients would be added. On the lattice this does not happen for b at least 1.

**Theorem 1.5 (The scale law as an equation for polynomials).**

$$\begin{aligned}&\forall \iota : \operatorname{Type}, \;R: \operatorname{CommRing}, \;b \in \mathbb{N}, \;1 \leq b \Rightarrow\\&\quad \forall p \in R[\mathbb{Z}^\iota], \;\operatorname{ScaleLaw}\left(F_p, b\right) \Leftrightarrow p(x)^b=p(x^b)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/LinearRules.scaleLaw_linearRule_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

One step on f, enlarged by b, is multiplication of the enlarged f by p(x^b). The b steps on the enlarged f are multiplication by the b-th power of p(x). So an equation between the two polynomials gives the law, and the law says that multiplication by the difference r of the two polynomials sends every enlarged configuration to zero.

Suppose that r is not zero. It has finitely many terms, and among their exponents there is one, u, that is maximal in the coordinatewise order. Take the configuration with the symbol 1 at the origin and 0 at all other cells. Its enlargement is 1 on the cube of the cells with all coordinates from 0 to b - 1, and 0 elsewhere. Read r times this enlargement at the cell u + (b - 1, ..., b - 1). The term of r with the exponent w contributes only if u + (b - 1, ..., b - 1) - w lies in the cube. Then no coordinate of w is smaller than that of u, and w = u because u is maximal. So the value at this cell is the coefficient of r at u, which is not zero, a contradiction. The argument needs no assumption on zero divisors in R and works for finitely or infinitely many coordinates.

**Theorem 1.6 (Monomials satisfy the equation over every ring).**

$$\begin{aligned}&\forall G: \operatorname{AddCommMonoid}, \;R: \operatorname{CommRing}, \;b \in \mathbb{N}, \;1 \leq b \Rightarrow \forall p \in R[G],\\&\quad (p=0 \lor \exists v \in G, \;c \in R, \;c^{b-1}=1 \land p=c x^v) \Rightarrow p(x)^b=p(x^b)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/LinearRules.pow_eq_dilate_of_monomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The b-th power of c x^v is c^b x^(b v), and c^b = c. The next theorem shows that over an integral domain there are no other solutions when b is at least 2 and not a power of the characteristic.

**Theorem 1.7 (Integral domains and scales foreign to the characteristic).**

$$\begin{aligned}&\forall \iota : \operatorname{Type}, \;R: \operatorname{IntegralDomain}, \;b \in \mathbb{N}, \;2 \leq b \land (\forall e \in \mathbb{N}, \;b \neq \operatorname{char}\left(R\right)^e) \Rightarrow\\&\quad \forall p \in R[\mathbb{Z}^\iota], \;\operatorname{ScaleLaw}\left(F_p, b\right) \Leftrightarrow\\&\quad \quad p=0 \lor \exists v \in \mathbb{Z}^\iota , \;c \in R, \;c^{b-1}=1 \land p=c x^v\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/LinearRules.scaleLaw_linearRule_iff_monomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In characteristic zero the assumption on b holds for every b at least 2. So a linear rule over the integers, the rational numbers or the complex numbers that looks the same at one scale is a shift, multiplied by a root of unity, or zero.

Order the exponents by a linear order that is compatible with addition, for instance lexicographically after a well-ordering of the coordinates. Suppose first that the characteristic does not divide b, and let v and w be the largest and the second largest exponent of p. The second largest exponent in the b-th power of p is (b - 1) v + w, with a coefficient that is not zero. In p(x^b) every exponent is a multiple of b, and the second largest one is b w. These exponents are different, so p cannot have two terms. If b is q m, where q is a power of the characteristic and m > 1 is prime to it, the same comparison is made with the q-th power of p.

**Theorem 1.8 (Powers of the characteristic).**

$$\begin{aligned}&\forall \iota : \operatorname{Type}, \;l \in \mathbb{N}, \;R: \operatorname{CommRing}, \;\operatorname{Prime}\left(l\right) \land \operatorname{char}\left(R\right)=l \Rightarrow\\&\quad \forall e \in \mathbb{N}, \;p \in R[\mathbb{Z}^\iota], \;\operatorname{ScaleLaw}\left(F_p, l^e\right) \Leftrightarrow \forall v \in \mathbb{Z}^\iota , \;(p_v)^{l^e}=p_v\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/LinearRules.scaleLaw_linearRule_iff_coeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* J.-P. Allouche; F. von Haeseler; H.-O. Peitgen; G. Skordev (1996). *Linear cellular automata, finite automata and Pascal's triangle*. DOI: [10.1016/0166-218X(94)00132-W](https://doi.org/10.1016/0166-218X(94)00132-W). URL: <https://webusers.imj-prg.fr/~jean-paul.allouche/ahps96.pdf>.

*Commentary.*

In characteristic l the l-th power of a sum is the sum of the l-th powers. So the power of p with exponent l^e has the terms of p(x^(l^e)), with every coefficient raised to that power, and the equation can be read coefficient by coefficient. The ring R need not be a domain.

Over the field with l elements every coefficient satisfies the condition, so every linear rule satisfies the scale law at all powers of l. That the condition is sufficient is a lemma of Allouche, von Haeseler, Peitgen and Skordev for polynomials in one variable. The theorem adds that it is necessary, and it allows several variables and negative exponents.

## References

- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/LinearRules.coeff_dilate_nsmul`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/LinearRules.dilate`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/LinearRules.dilate_single`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/LinearRules.linearRule`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/LinearRules.pow_eq_dilate_of_monomial`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/LinearRules.scaleLaw_linearRule_iff`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/LinearRules.scaleLaw_linearRule_iff_coeff`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/LinearRules.scaleLaw_linearRule_iff_monomial`
- Dependency: [D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets](ScaleSets.md)
