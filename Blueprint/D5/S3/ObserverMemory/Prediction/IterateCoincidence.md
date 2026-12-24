# Iterates that agree on all self-maps

## Abstract

When two iterates agree on every self-map of a finite type, and how many iterate operations there are.

Let α be a finite type with |α| elements. For a self-map f of α, the iterate of order a applies f exactly a times, and the iterate of order 0 is the identity. Write L for the least common multiple of 1, 2, …, |α|, which is Nat.lcmUpto at |α| in Mathlib. All exponents are natural numbers.

**Theorem 1.1 (Which exponents agree on every self-map).**

$$\begin{aligned}&\forall a,b\in\mathbb{N},\quad (\forall f:\alpha\to \alpha, f^{a}=f^{b})\iff\\&a=b\lor (\lvert\alpha\rvert-1\le a\land \lvert\alpha\rvert-1\le b\land a\equiv b \operatorname{mod} \operatorname{lcm}\{l\in\mathbb{N}\mid 1\le l\le \lvert\alpha\rvert\})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Prediction/IterateCoincidence.forall_iterate_eq_iff` (`✓ std3`). ∎

*Citation.* Andrei A. Bulatov; Olga Karpova; Arseny M. Shur; Konstantin Startsev (2017). *Lower Bounds on Words Separation: Are There Short Identities in Transformation Semigroups?*. DOI: [10.37236/6450](https://doi.org/10.37236/6450). URL: <https://doi.org/10.37236/6450>.

*Commentary.*

The subtraction is truncated at 0. For the empty type and for one element the threshold is 0 and L = 1, so all exponents agree, as they must.

Suppose first that both exponents are at least |α| − 1 and congruent modulo L. Every orbit enters a cycle of some length p after at most |α| − p steps. Then p is at most |α|, so p divides L, and the two iterates agree at every point.

Conversely, let the iterates of two different orders a and b agree on every self-map. Number the elements 0, 1, …, |α| − 1. On the path that sends i to the smaller of i + 1 and |α| − 1, the point 0 is at the smaller of s and |α| − 1 after s steps, so both exponents are at least |α| − 1. For each l from 1 to |α| take the cycle of length l on 0, …, l − 1 and fix all other points. The point 0 is then at the remainder of s modulo l after s steps, so l divides the difference of the exponents. Hence L divides it.

The threshold and the modulus come from different maps, which is why both are sharp at once. Bulatov, Karpova, Shur and Startsev state, without proof, the case a = |α| − 1, b = |α| − 1 + L as the shortest irreducible unary identity of the semigroup of all self-maps. The classification of all pairs is proved here directly.

**Theorem 1.2 (The number of iterate operations).**

$$\lvert\{(f:\alpha\to \alpha)\mapsto f^{a}\mid a\in\mathbb{N}\}\rvert=(\lvert\alpha\rvert-1)+\operatorname{lcm}\{l\in\mathbb{N}\mid 1\le l\le \lvert\alpha\rvert\}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Prediction/IterateCoincidence.ncard_range_iterate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each exponent a gives one operation, which sends every self-map f of α to its iterate of order a. Two exponents give the same operation exactly under the condition of the classification.

The exponents below |α| − 1 are each alone in their class. An exponent at least |α| − 1 is equivalent to exactly one exponent among the L consecutive values starting at |α| − 1. The exponents smaller than (|α| − 1) + L therefore represent every operation exactly once.

## References

- Truth anchor: `D5/S3/ObserverMemory/Prediction/IterateCoincidence.forall_iterate_eq_iff`
- Truth anchor: `D5/S3/ObserverMemory/Prediction/IterateCoincidence.ncard_range_iterate`
- Dependency: [D5/S3/ObserverMemory/Prediction/FiniteOrbitPeriodBound](FiniteOrbitPeriodBound.md)
