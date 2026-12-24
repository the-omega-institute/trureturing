# Denominators of the Grover success amplitudes

## Abstract

Reduced denominators of the Grover amplitudes and the rational marked fractions with certain hits, certain misses or repeated success probabilities.

**Theorem 1.1 (The denominator after t steps is a t-th power).**

$$\begin{aligned}\forall \lambda \in \mathbb{Q}, 0 \le \lambda \le 1 \Rightarrow \operatorname{let} D=\operatorname{den}\left(4\lambda\right), P\left(t\right)=(\operatorname{sin}\left((2t+1) \operatorname{arcsin}\left(\sqrt{\lambda}\right)\right))^{2}:\\(\exists W: \mathbb{N} \to \mathbb{Q}, \forall t \in \mathbb{N}, \operatorname{den}\left(W\left(t\right)\right)=D^{t} \land \operatorname{sin}\left((2t+1) \operatorname{arcsin}\left(\sqrt{\lambda}\right)\right)=\sqrt{\lambda} W\left(t\right) \land P\left(t\right)=\lambda W\left(t\right)^{2}) \land\\(D \neq 1 \Rightarrow \operatorname{Injective}\left(P\right) \land \forall t \in \mathbb{N}, 0 < P\left(t\right) < 1) \land\\(\forall t \in \mathbb{N}, P\left(t\right)=0 \Leftrightarrow \lambda=0 \lor (\lambda=\frac{3}{4} \land t \operatorname{mod} 3=1)) \land\\(\forall t \in \mathbb{N}, P\left(t\right)=1 \Leftrightarrow \lambda=1 \lor (\lambda=\frac{1}{4} \land t \operatorname{mod} 3=1)) \land\\(\operatorname{Injective}\left(P\right) \Leftrightarrow \lambda \neq 0 \land \lambda \neq \frac{1}{4} \land \lambda \neq \frac{1}{2} \land \lambda \neq \frac{3}{4} \land \lambda \neq 1) \land\\(\forall s, t \in \mathbb{N}, P\left(s\right)=P\left(t\right) \Leftrightarrow s=t \lor \lambda=0 \lor \lambda=\frac{1}{2} \lor \lambda=1 \lor ((\lambda=\frac{1}{4} \lor \lambda=\frac{3}{4}) \land (s \operatorname{mod} 3=1 \Leftrightarrow t \operatorname{mod} 3=1)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/GroverBand/GroverAmplitudeDenominators.grover_amplitude_denominators` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zijian Diao (2010). *Exactness of the Original Grover Search Algorithm*. DOI: [10.1103/PhysRevA.82.044301](https://doi.org/10.1103/PhysRevA.82.044301). URL: <https://arxiv.org/abs/1010.3652>.

*Commentary.*

Here lambda is the rational initial success probability, such as the fraction M/N of marked items, and P(t) is the success probability after t Grover steps. The number D is the reduced denominator of 4 lambda. The rational number W(t) is the amplitude after t steps divided by the initial amplitude. The clause P(t)=1 only for lambda=1/4, apart from the case in which every item is marked, is the exactness theorem of Diao. The proof given here uses denominators only.

Put W(0)=1, W(1)=3-4 lambda and W(t+2)=(2-4 lambda)W(t+1)-W(t). The addition formulas for the sine give the amplitude identity by two-step induction. Write 4 lambda=r/D in lowest terms. The integers w(t)=D^t W(t) satisfy w(t+2)=(2D-r)w(t+1)-D^2 w(t), which is congruent to -r w(t+1) modulo D. Hence every w(t) is coprime to D, and the reduced denominator of W(t) is exactly D^t.

If D is larger than one, P(s)=P(t) gives W(s)=W(t) or W(s)=-W(t), so D^s=D^t and s=t. An exact hit means lambda W(t)^2=1, that is r w(t)^2=4 D^(2t+1). Then D divides r w(t)^2 and is coprime to it, so D=1. An exact miss gives W(t)=0, whose denominator is one, so again D=1 because W(0) is not zero. The remaining values with D=1 are 0, 1/4, 1/2, 3/4 and 1. At the four nonzero ones W(t)^2 depends only on whether t leaves remainder 1 modulo 3. At lambda=0 the probability is zero at every step.

This gives the exact step lists. At lambda=0, 1/2 and 1 the probability is constant, equal to lambda. At lambda=1/4 it is 1 at the steps t=1, 4, 7 and so on, and 1/4 at all other steps. At lambda=3/4 it is 0 at the steps t=1, 4, 7 and so on, and 3/4 at all other steps. Distinctness of the values for D larger than one also follows from Niven's theorem on rational cosines of rational angles, which is available in Mathlib as niven. The content of this module is the denominator law.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/GroverBand/GroverAmplitudeDenominators.grover_amplitude_denominators`
