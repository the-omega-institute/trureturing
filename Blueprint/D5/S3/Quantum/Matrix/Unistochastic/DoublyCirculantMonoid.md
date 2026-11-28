# Failure of doubly circulant unistochastic closure

## Abstract

The doubly circulant unistochastic set fails closure under squaring.

**Definition 1.1 (The monoid conjecture).**

$$claim = \forall (d: \mathbb{N}), (0 < d) \Rightarrow (\operatorname{HasCirculantLift}\left((1: \operatorname{Matrix}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right), \mathbb{R}\right))\right) \land (\forall (A: \operatorname{Matrix}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right), \mathbb{R}\right)), \forall (B: \operatorname{Matrix}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right), \mathbb{R}\right)), (\operatorname{HasCirculantLift}\left(A\right)) \Rightarrow ((\operatorname{HasCirculantLift}\left(B\right)) \Rightarrow (\operatorname{HasCirculantLift}\left((A \cdot B)\right)))))$$

*Formalization.* `D5/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid.claim` (`✓ std3`).

*Citation.* Grzegorz Rajchel-Mieldzioć, Kamil Korzekwa, Zbigniew Puchała, Karol Życzkowski (2021). *Algebraic and geometric structures inside the Birkhoff polytope*. DOI: [10.1063/5.0046581](https://doi.org/10.1063/5.0046581). URL: <https://arxiv.org/abs/2101.11288>.

*Commentary.*

Section IV.2 of arXiv:2101.11288v1 conjectures that doubly circulant unistochastic matrices form a monoid. In every positive dimension the identity and the product of any two members must have complex circulant unitary lifts, with membership defined by entrywise squared norms. The operation is ordinary matrix multiplication, which is associative.

**Theorem 1.2 (Refutation by a square in dimension ten).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid.result` (`✓ std3`). ∎

*Resolves.* `Problems/rajchel-korzekwa-puchala-zyczkowski-2021-doubly-circulant-monoid` (refuted) by `D5/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"rajchel-korzekwa-puchala-zyczkowski-2021-doubly-circulant-monoid","declaration_gid":"D5/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Grzegorz Rajchel-Mieldzioć, Kamil Korzekwa, Zbigniew Puchała, Karol Życzkowski (2021). *Algebraic and geometric structures inside the Birkhoff polytope*. DOI: [10.1063/5.0046581](https://doi.org/10.1063/5.0046581). URL: <https://arxiv.org/abs/2101.11288>.

*Commentary.*

Let S be the cyclic shift in dimension 2m and put Q = Sᵐ. For m at least five, the orthogonal projections (I + Q)/2 and (I − Q)/2 give the circulant unitary U = (I + Q)/2 + S(I − Q)/2. Its entrywise squared norms give B. In each block of B² the offsets 0, 1 and 2 have weights 1/8, 1/4 and 1/8. For a putative lift, the row equations at lags 1 and m + 1 and at lags 2 and m + 2 give the lag-one and lag-two autocorrelations in each Q sector by addition and subtraction. These equations leave at most one nonzero coefficient in each sector. One of the three residues would then vanish in both sectors, contradicting the three positive weights. Setting m to five refutes the quantified claim.

## References

- Truth anchor: `D5/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid.claim`
- Truth anchor: `D5/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid.result`
- Dependency: [D5/S3/Quantum/Matrix/CirculantUnitaryLiftRefutation](../CirculantUnitaryLiftRefutation.md)
