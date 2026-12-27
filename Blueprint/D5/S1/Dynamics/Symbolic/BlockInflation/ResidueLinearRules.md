# Linear Rules Modulo a Prime Power

## Abstract

Over the integers modulo a prime power l^k, multiplication by p satisfies the scale law at a power of l exactly when p is a monomial times an l^(k-1)-th power; at the other scales only monomials remain.

Modulo 4, the rule with the polynomial 1 + x does not satisfy the scale law at 2: its square is 1 + 2 x + x^2 and not 1 + x^2. But the rule with the polynomial (1 + x)^2 does. Its square is 1 + 4 x + 6 x^2 + 4 x^3 + x^4, which is 1 + 2 x^2 + x^4 modulo 4, and this is the same polynomial in x^2.

The example is general. The integers modulo l^k have nilpotent elements when k is at least 2, and the law selects the polynomials that are, up to a monomial, powers with the exponent l^(k-1). For k = 1 this is no condition, in agreement with the case of a field with l elements.

**Theorem 1.1 (Powers of the prime itself).**

$$\begin{aligned}&\forall \iota : \operatorname{Type}, \;l, k, e \in \mathbb{N}, \;\operatorname{Prime}\left(l\right) \land e \neq 0 \Rightarrow\\&\quad \forall p \in (\mathbb{Z}/l^k)[\mathbb{Z}^\iota], \;\operatorname{ScaleLaw}\left(F_p, l^e\right) \Leftrightarrow \exists a \in \mathbb{Z}^\iota , \;g \in (\mathbb{Z}/l^k)[\mathbb{Z}^\iota], \;p=x^a g^{l^{k-1}}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/ResidueLinearRules.scaleLaw_linearRule_zmod_iff_power` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* J.-P. Allouche; F. von Haeseler; H.-O. Peitgen; G. Skordev (1996). *Linear cellular automata, finite automata and Pascal's triangle*. DOI: [10.1016/0166-218X(94)00132-W](https://doi.org/10.1016/0166-218X(94)00132-W). URL: <https://webusers.imj-prg.fr/~jean-paul.allouche/ahps96.pdf>.

*Commentary.*

The zero polynomial is the case g = 0. For k = 0 the ring is zero, the exponent k - 1 is read as 0, and both sides are true. The condition does not depend on e. So the law at one power of l larger than 1 gives the law at all powers of l.

If p is a power of this kind, the law follows from the fact that two polynomials that agree modulo l have equal powers with the exponent l^(k-1) modulo l^k. This half is known in one variable from work on cellular automata and automatic sequences.

For the converse, a solution is determined by its values modulo l, and it is itself a solution at the scale l. The proof lifts the exponent one step at a time. Suppose that p is x^a times the power of h with exponent l^j modulo l^(j+1), where j < k - 1. Applying the derivation that multiplies x^v by a coordinate of v to the equation for p shows, modulo l, that this derivation maps h to a constant multiple of h, for every coordinate. So all exponents of h modulo l lie in one class modulo l, which means that h is a monomial times an l-th power modulo l, and the exponent rises from l^j to l^(j+1).

**Theorem 1.2 (The other scales).**

$$\begin{aligned}&\forall \iota : \operatorname{Type}, \;l, k, b \in \mathbb{N}, \;\operatorname{Prime}\left(l\right) \land 2 \leq b \land (\forall e \in \mathbb{N}, \;b \neq l^e) \Rightarrow\\&\quad \forall p \in (\mathbb{Z}/l^k)[\mathbb{Z}^\iota], \;\operatorname{ScaleLaw}\left(F_p, b\right) \Leftrightarrow\\&\quad \quad p=0 \lor \exists v \in \mathbb{Z}^\iota , \;c \in \mathbb{Z}/l^k, \;c^{b-1}=1 \land p=c x^v\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/ResidueLinearRules.scaleLaw_linearRule_zmod_iff_monomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Modulo l the theorem on integral domains applies, and p is zero or a monomial modulo l. If p is zero modulo l, a high power of p is zero, and the law, used several times, gives p = 0. Otherwise p is a monomial plus a remainder divisible by l. Let l^s be the exact power of l that divides the remainder. Comparing the terms of order l^s on the two sides of the equation gives an exponent that would have to be equal to the exponent of the monomial, so the remainder is zero.

**Theorem 1.3 (Composite moduli).**

$$\begin{aligned}&\forall \iota : \operatorname{Type}, \;n, b \in \mathbb{N}, \;n \neq 0 \land 1 \leq b \Rightarrow\\&\quad \forall p \in (\mathbb{Z}/n)[\mathbb{Z}^\iota], \;\operatorname{ScaleLaw}\left(F_p, b\right) \Leftrightarrow \forall l \in \mathbb{N}, \;\operatorname{Prime}\left(l\right) \land l \mid n \Rightarrow \operatorname{ScaleLaw}\left(F_{p_{(l)}}, b\right)\\&\quad \quad \operatorname{where} \quad p_{(l)} \in (\mathbb{Z}/l^{v_l(n)})[\mathbb{Z}^\iota], \quad p_{(l)} \equiv p\;(\operatorname{mod}\;l^{v_l(n)})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/ResidueLinearRules.scaleLaw_linearRule_zmod_iff_primePow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here v_l(n) is the exponent of the prime l in n, and p_(l) is p with all coefficients reduced modulo that power of l. By the Chinese remainder theorem an equation modulo n is the conjunction of the equations modulo the prime powers that divide n exactly.

Together with the two theorems above this decides the law for every modulus. Modulo 6 and at b = 2, for example, p may be any polynomial modulo 2, while modulo 3 it has to be zero or a monomial with the coefficient 1.

## References

- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/ResidueLinearRules.scaleLaw_linearRule_zmod_iff_monomial`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/ResidueLinearRules.scaleLaw_linearRule_zmod_iff_power`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/ResidueLinearRules.scaleLaw_linearRule_zmod_iff_primePow`
- Dependency: [D5/S1/Dynamics/Symbolic/BlockInflation/LinearRules](LinearRules.md)
- Dependency: [D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets](ScaleSets.md)
