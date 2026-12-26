# Repeated single actions do not bound the error

## Abstract

Equal costs on repeated single actions leave the error of mixed archives unbounded.

There are two states, two actions and two readings, each named 0 and 1, and both states are listed as starts. A step function, costs and a comparison of readings are given as in the module on the uniform error of an archive clock. The word word(a, b) is the archive with the actions a and b in this order, each with reading 0. The statement run(w, x, y, c) says that the archive w is legal from x with the recorded readings, ends at y and has cost c. The statement decoder(r) says that some integer estimate from the archive alone has error at most r on every replay from the two starts.

The mathematics belongs to OmegaMath, and the refutation applies its proof.

**Definition 1.1 (The claim about repeated single actions).**

$$claim \Leftrightarrow {(\forall step, cost, same, \left(\left(\left({(\forall a, b, \operatorname{same}\left(a, b\right) \Leftrightarrow a = b)} \land {(\forall x, a, {(\operatorname{cost}\left(x, a\right) = 1 \lor \operatorname{cost}\left(x, a\right) = 2)})}\right) \land {(\forall a, x, \operatorname{run}\left(\operatorname{word}\left(a, a\right), x, x, 3\right))}\right) \land {(\exists a, b, \left(\operatorname{run}\left(\operatorname{word}\left(0, 1\right), 0, 0, a\right) \land \operatorname{run}\left(\operatorname{word}\left(0, 1\right), 1, 1, b\right)\right) \land \operatorname{minus}\left(a, b\right) = 2)}\right) \Rightarrow {(\exists r, \operatorname{decoder}\left(r\right))})}$$

*Formalization.* `D5/S3/ObserverMemory/Algorithms/ArchiveClock/UnaryAgreementRefutation.UnaryAgreementBoundsError` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first hypothesis says that the comparison of readings decides equality. The second bounds the costs of single steps. The third says that each action repeated twice returns to either state at the same cost 3. The fourth says that the action 0 followed by the action 1 returns to either state, with a cost from the state 0 that is larger by 2 than the cost from the state 1. The claim concludes that some finite r is a uniform error.

The fourth hypothesis is part of the claim so that its refutation also records the gap of the mixed return. The refutation therefore implies that the claim without this hypothesis is false as well.

**Theorem 1.2 (The claim is false).**

$$\neg {(claim)}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ArchiveClock/UnaryAgreementRefutation.unary_agreement_does_not_bound_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the witness both actions exchange the two states and return the reading 0. A step costs 2 when the action equals the state, and 1 otherwise. From the state 0 the action 0 followed by the action 1 costs 4, and from the state 1 it costs 2. Each repetition of this word adds 2 to the difference of the two costs, while the two archives stay equal. Hence no r is a uniform error.

This applies Omega.Computability.archive_unary_agreement_allows_unbounded_mixed_gap, which gives a witness of the four hypotheses for which decoder(r) fails for every r.

## References

- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/UnaryAgreementRefutation.UnaryAgreementBoundsError`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ArchiveClock/UnaryAgreementRefutation.unary_agreement_does_not_bound_error`
