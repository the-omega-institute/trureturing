# The capture offset in Finch recurrence A

## Abstract

A source sequence with least eventual period four has capture offset nine at lag two and six at every larger lag.

Fix a lag k at least two. The sequence takes values in the integers modulo three, starts with k minus one zeros and then one, and satisfies x(n)=x(n-1)+x(n-k)^2 for n greater than k. Index zero is unused. A run begins at or beyond k+1 and consists of zeros four apart with no other zeros between them. Put G=ceil((k-1)/4). The capture point z is the least endpoint of a run with G gaps. The preperiod is the least natural m such that x(n+4)=x(n) for every n greater than m.

**Theorem 1.1 (The offset under least eventual period four).**

$$(\forall k \in \mathrm{Nat},\; (2 \le k) \Rightarrow (\exists x \in \mathrm{Nat} \to \operatorname{ZMod}\left(3\right),\; \operatorname{IsSourceSequence}\left(k, x\right))) \land (\forall k \in \mathrm{Nat},\; \forall x \in \mathrm{Nat} \to \operatorname{ZMod}\left(3\right),\; (2 \le k) \Rightarrow ((\operatorname{IsSourceSequence}\left(k, x\right)) \Rightarrow ((\operatorname{HasLeastEventualPeriod}\left(x, 4\right)) \Rightarrow (\exists z \in \mathrm{Nat},\; \exists m \in \mathrm{Nat},\; (\operatorname{IsCapturePoint}\left(k, x, z\right)) \land \left((\operatorname{IsPreperiod}\left(x, m\right)) \land (((k = 2) \Rightarrow ((z: \mathrm{Int}) - (m: \mathrm{Int}) = 9)) \land ((\neg k = 2) \Rightarrow ((z: \mathrm{Int}) - (m: \mathrm{Int}) = 6)))\right)))))$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Finch/FinchCaptureOffsetClassification.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Steven Finch (2026). *Three Quadratic Recurrences Modulo 3: What We Can Prove and What We Can Guess*. URL: <https://arxiv.org/abs/2610.34300v1>.

*Commentary.*

A source sequence exists for each k at least two. For every such source whose least eventual period is four, both least indices exist. Their integer difference is nine when k=2 and six otherwise. The period assumption itself forces k modulo four to be two or three. The result does not decide which lags actually have least eventual period four. The original offset-six conjecture includes k=2 and is false.

In a late four-cycle, summing the recurrence differences shows that the number of nonzero entries is either zero or three. A zero cycle would have period one, so there is exactly one zero per four positions. A lag congruent to zero would force the value preceding that zero to vanish. A lag congruent to one would force its successor to vanish. Both contradict this zero pattern.

Each gap between zeros reads 0,1,*,2,0. In the last gap of a capturing run, the delayed zero forces its middle entry to be one or two according to the lag residue. The resulting four-periodic pattern propagates forward by the recurrence. At k at least six, the previous gap extends this agreement back to z-5. If periodicity started before z-6, comparison with the recurrence would create a zero at s-4 and three following nonzeros, where s is the first zero of the capturing run. This would give a qualifying run ending at z-4, contradicting minimality. For k=3, the least indices are z=11 and m=5. At k=2, the repeated word 0112 gives z=9 and m=0.

## References

- Truth anchor: `D5/S1/Recurrence/Finch/FinchCaptureOffsetClassification.result`
- Dependency: [D5/S0/Certificates/FinchConjecture23CaptureOffsetRefutation](../../../S0/Certificates/FinchConjecture23CaptureOffsetRefutation.md)
