# Commuting Fractions in FRACTRAN

## Abstract

Two different fractions in lowest terms act on the natural numbers by commuting maps exactly when neither denominator shares a prime with the other fraction.

Conway's language FRACTRAN runs a list of positive fractions on a natural number: multiply the number by the first fraction that gives an integer. A program with one fraction A/D sends n to nA/D when D divides n, and leaves n unchanged otherwise. For a fraction in lowest terms, D divides n exactly when nA/D is an integer. The map advance below is this one step.

Reading a positive number as its vector of prime exponents turns a fraction in lowest terms into a guarded rule. The denominator is the guard and the numerator is what is added. Whether two fractions commute is therefore a question about shared primes.

**Theorem 1.1 (Two fractions commute when three pairs are coprime).**

$$\begin{aligned}&\forall (u, v: \operatorname{Fraction}), \operatorname{Coprime}\left(a_{u}, d_{u}\right) \Rightarrow \operatorname{Coprime}\left(a_{v}, d_{v}\right) \Rightarrow\\&\quad (\operatorname{advance}_{u} \circ \operatorname{advance}_{v}=\operatorname{advance}_{v} \circ \operatorname{advance}_{u} \Leftrightarrow u=v \lor\\&\quad \quad (\operatorname{Coprime}\left(d_{u}, d_{v}\right) \land \operatorname{Coprime}\left(a_{u}, d_{v}\right) \land \operatorname{Coprime}\left(a_{v}, d_{u}\right)))\\&\quad \land (u\neq v \Rightarrow \forall p \in \mathbb{N},\;\operatorname{Prime}\left(p\right) \Rightarrow\\&\quad \quad p \mid \gcd(d_{u}, d_{v}) \cdot \gcd(a_{u}, d_{v}) \cdot \gcd(a_{v}, d_{u}) \Rightarrow\\&\quad \quad \operatorname{advance}_{u}\left(\operatorname{advance}_{v}\left(\frac{d_{u} \cdot d_{v}}{p}\right)\right) \neq \operatorname{advance}_{v}\left(\operatorname{advance}_{u}\left(\frac{d_{u} \cdot d_{v}}{p}\right)\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/GuardedRules/FractionCommutation.advance_commute_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* J. H. Conway (1987). *FRACTRAN: A Simple Universal Programming Language for Arithmetic*. DOI: [10.1007/978-1-4612-4808-8_2](https://doi.org/10.1007/978-1-4612-4808-8_2).

*Commentary.*

The two fractions are a_u/d_u and a_v/d_v, with positive numerators and denominators, both in lowest terms. For different fractions the maps commute exactly when the denominators share no prime and neither numerator shares a prime with the denominator of the other fraction. The numerators may share primes.

If a prime p divides one of the three greatest common divisors, the number d_u d_v / p already tells the two orders apart. For 1/2 and 1/4 the prime is 2 and the number is 4: applying 1/2 first gives 2, which 1/4 leaves unchanged, while applying 1/4 first gives 1. The fractions have to be in lowest terms: written as 2/2, the number one leaves every n unchanged and commutes with 1/2, although both denominators are even. These two examples were checked by hand and are not compiled in Lean.

The number zero is a fixed point of both maps. On positive numbers, multiplication by a fraction becomes a guarded rule on prime exponents, whose conflict set consists of the primes dividing the three greatest common divisors.

## References

- Truth anchor: `D5/S0/Computability/GuardedRules/FractionCommutation.advance_commute_iff`
- Dependency: [D5/S0/Computability/GuardedRules/Commutation](Commutation.md)
