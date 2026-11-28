# Failure of doubly circulant unistochastic closure

## Abstract

The doubly circulant unistochastic set fails closure under squaring.

**Definition 1.1 (The monoid conjecture).**

$$claim = \forall (d: \mathbb{N}), (0 < d) \Rightarrow (\operatorname{HasCirculantLift}\left((1: \operatorname{Matrix}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right), \mathbb{R}\right))\right) \land (\forall (A: \operatorname{Matrix}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right), \mathbb{R}\right)), \forall (B: \operatorname{Matrix}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right), \mathbb{R}\right)), (\operatorname{HasCirculantLift}\left(A\right)) \Rightarrow ((\operatorname{HasCirculantLift}\left(B\right)) \Rightarrow (\operatorname{HasCirculantLift}\left((A \cdot B)\right)))))$$

*Formalization.* `D5/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid.claim` (`✓ std3`).

*Citation.* Grzegorz Rajchel-Mieldzioć, Kamil Korzekwa, Zbigniew Puchała, Karol Życzkowski (2021). *Algebraic and geometric structures inside the Birkhoff polytope*. DOI: [10.1063/5.0046581](https://doi.org/10.1063/5.0046581). URL: <https://arxiv.org/abs/2101.11288>.

*Commentary.*

Section IV.2 of arXiv:2101.11288v1 conjectures that doubly circulant unistochastic matrices form a monoid. In Definition 6, a real matrix B has such a lift if there is a complex unitary U with entries Uᵢⱼ = z(i − j) for a vector z indexed modulo d, and Bᵢⱼ = |Uᵢⱼ|². The claim requires the identity and the product of any two members to have such lifts in every positive dimension. Ordinary matrix multiplication supplies associativity, and the complex identity supplies the identity lift.

**Theorem 1.2 (Refutation by a square in dimension ten).**

$$\neg (\forall (d: \mathbb{N}), (0 < d) \Rightarrow (\operatorname{HasCirculantLift}\left((1: \operatorname{Matrix}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right), \mathbb{R}\right))\right) \land (\forall (A: \operatorname{Matrix}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right), \mathbb{R}\right)), \forall (B: \operatorname{Matrix}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right), \mathbb{R}\right)), (\operatorname{HasCirculantLift}\left(A\right)) \Rightarrow ((\operatorname{HasCirculantLift}\left(B\right)) \Rightarrow (\operatorname{HasCirculantLift}\left((A \cdot B)\right))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid.result` (`✓ std3`). ∎

*Resolves.* `Problems/rajchel-korzekwa-puchala-zyczkowski-2021-doubly-circulant-monoid` (refuted) by `D5/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"rajchel-korzekwa-puchala-zyczkowski-2021-doubly-circulant-monoid","declaration_gid":"D5/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Grzegorz Rajchel-Mieldzioć, Kamil Korzekwa, Zbigniew Puchała, Karol Życzkowski (2021). *Algebraic and geometric structures inside the Birkhoff polytope*. DOI: [10.1063/5.0046581](https://doi.org/10.1063/5.0046581). URL: <https://arxiv.org/abs/2101.11288>.

*Commentary.*

Let S send eⱼ to eⱼ₊₁ on cyclic indices in dimension 2m and put Q = Sᵐ. For m at least five, the orthogonal projections (I + Q)/2 and (I − Q)/2 give the circulant unitary U = (I + Q)/2 + S(I − Q)/2. Its entrywise squared norms give B = (I + Q)(I + S)/4. In the first column of B² the offsets 0, 1, 2 and m, m + 1, m + 2 carry weights 1/8, 1/4, 1/8 in each triple, with all other entries zero. For a putative lift, the row equations at lags 1 and m + 1 and at lags 2 and m + 2 give the lag-one and lag-two autocorrelations in each Q sector by addition and subtraction. These equations leave at most one nonzero coefficient in each sector. One of the three residues would then vanish in both sectors, contradicting the three positive weights. This gives a counterexample in every even dimension at least ten. Setting m to five refutes the quantified claim.

## References

- Truth anchor: `D5/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid.claim`
- Truth anchor: `D5/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid.result`
- Dependency: [D5/S3/Quantum/Matrix/CirculantUnitaryLiftRefutation](../CirculantUnitaryLiftRefutation.md)
