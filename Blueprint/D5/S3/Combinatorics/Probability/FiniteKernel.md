# FiniteKernel

## Abstract

On a nonempty finite state space, a nonnegative kernel Q with a positive harmonic function h gives the transition P(x,y)=Q(x,y)h(y)/h(x). If an involution c satisfies the weighted reversal Q(x,y)=Q(c(y),c(x)) and the positive edges of P connect every ordered pair by directed paths, the normalized weights h(x)h(c(x)) give the unique stationary probability for P and are invariant under c.

A maximizer of the ratio of a stationary weight to the product forces the same ratio at each predecessor along a positive edge. Directed paths then give the same ratio at every state.

**Definition 1.1 (Stationary).**

Lean statement: `D5/S3/Combinatorics/Probability/FiniteKernel.Stationary`

*Formalization.* `D5/S3/Combinatorics/Probability/FiniteKernel.Stationary` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def Stationary (P : S → S → F) (u : S → F) : Prop

**Definition 1.2 (StationaryProbability).**

Lean statement: `D5/S3/Combinatorics/Probability/FiniteKernel.StationaryProbability`

*Formalization.* `D5/S3/Combinatorics/Probability/FiniteKernel.StationaryProbability` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def StationaryProbability (P : S → S → F) (u : S → F) : Prop

**Definition 1.3 (doob).**

Lean statement: `D5/S3/Combinatorics/Probability/FiniteKernel.doob`

*Formalization.* `D5/S3/Combinatorics/Probability/FiniteKernel.doob` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def doob (Q : S → S → F) (h : S → F) (x y : S) : F

**Theorem 1.4 (stationary_product).**

Lean statement: `D5/S3/Combinatorics/Probability/FiniteKernel.stationary_product`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/FiniteKernel.stationary_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem stationary_product (Q : S → S → F) (h : S → F) (c : S ≃ S) (positive : ∀ x, 0 < h x) (harmonic : ∀ x, (∑ y, Q x y * h y) = h x) (reverse : ∀ x y, Q x y = Q (c y) (c x)) : Stationary (doob Q h) (fun x => h x * h (c x))

**Theorem 1.5 (unique_normalized_product).**

Lean statement: `D5/S3/Combinatorics/Probability/FiniteKernel.unique_normalized_product`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/FiniteKernel.unique_normalized_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem unique_normalized_product [Nonempty S] (Q : S → S → F) (h : S → F) (c : S ≃ S) (involutive : Function.Involutive c) (nonnegative : ∀ x y, 0 ≤ Q x y) (positive : ∀ x, 0 < h x) (harmonic : ∀ x, (∑ y, Q x y * h y) = h x) (reverse : ∀ x y, Q x y = Q (c y) (c x)) (connected : ∀ x y, Relation.ReflTransGen (fun a b => 0 < doob Q h a b) x y) : let w := fun x => h x * h (c x) let Z := ∑ x, w x let π := fun x => w x / Z StationaryProbability (doob Q h) π ∧ (∀ u, StationaryProbability (doob Q h) u → u = π) ∧ (∀ x, π (c x) = π x)

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/FiniteKernel.Stationary`
- Truth anchor: `D5/S3/Combinatorics/Probability/FiniteKernel.StationaryProbability`
- Truth anchor: `D5/S3/Combinatorics/Probability/FiniteKernel.doob`
- Truth anchor: `D5/S3/Combinatorics/Probability/FiniteKernel.stationary_product`
- Truth anchor: `D5/S3/Combinatorics/Probability/FiniteKernel.unique_normalized_product`
