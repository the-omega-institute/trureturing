---
bibkey: kaur2026fixedresets
authors: Jasleen Kaur; Abhinash Kumar Roy; Alexei Gilchrist; Christina Giarmatzi
year: 2026
title: "Learning non-Markovian noise on a quantum processor"
doi: 10.48550/arXiv.2611.40724
url: https://arxiv.org/abs/2611.40724v1
claim: "Restricted observations using a single fixed-output causal-break instrument support prediction on the experimental family. The conclusion asks how this prediction extends to more time steps."
strata_touched: []
license: citation-only
triage: anchor
---

# Relative-entropy memory under fixed quantum resets

The restricted instrument measures the incoming system, retains the outcome and prepares a fixed state. The paper uses relative entropy from the normalized process Choi state to the nearest Markov product and asks about extending prediction to more time steps. Instrument-dependent Markov order and blind spots of other limited testers have earlier formulations. [Kaur et al., Eq. (4)–(5)](https://arxiv.org/html/2611.40724v1#Sx1.p5) · [Conclusion](https://arxiv.org/html/2611.40724v1#Sx2) · [Taranto et al., §III.B](https://arxiv.org/html/1810.10809#S3.SS2) · [Srivastava et al., §V.B](https://arxiv.org/html/2510.13051v2#S5.SS2)

A finite environment can select one reset-preserving unitary and apply it on every link. Independent resampling from the same unitary ensemble gives a Markov process. The two processes give identical joint data under the prescribed resets, with arbitrary first preparation and retained intermediate outcomes. For a nonmaximally mixed qubit reset, a uniform two-state environment using the identity and an eigenbasis phase flip gives an exact gap of n−1 bits on n links. A single prescribed reset amid otherwise unrestricted interventions already leaves a positive gap. [Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1174)

For a reset menu whose joint commutant acts as a direct sum of blocks of size nₐ with multiplicity mₐ, set wₐ = mₐnₐ/d. The sharp hidden rate for mixtures of reset-preserving unitary links is H(w) + 2Σₐ wₐ log₂ nₐ. The Choi vector has block mass wₐ and a carrier of dimension nₐ² in each block. Pinching bounds the marginal entropy. A minimal Fourier ensemble has R = Σₐ nₐ² labels. If p lists the maximizing Choi eigenvalues, the exact gap in this realization is n times the rate minus the entropy of the n-fold circular convolution of p on R labels. With an explicit classical record of each random choice, the independent implementation has (n−1)H(K) more conditional record entropy than the persistent implementation when the tester data are accessible. Relating that entropy to work requires a specified physical reset. [Minimal twirl construction](https://arxiv.org/html/2005.07056#S4) · [Proof and erasure assumptions](https://github.com/the-omega-institute/trureturing-requests/issues/1174) · [Conditional erasure](https://arxiv.org/abs/1009.1630)

Allowing conditional CPTP links that preserve one pure reset raises the sharp rate. Put α = (d−1)/d. The optimum is α log₂(1 + (d−1)d^(1/α)). It comes from the Holevo information of the normalized link Choi ensemble. A Stinespring majorization bounds each branch entropy, and a three-block pinching bounds the entropy of the average. The minimum number of persistent labels in a finite ensemble attaining the rate is 2+(d−1)². For a qubit the rate is ½ log₂ 5, attained by the identity, phase flip and pure reset with weights 2/5, 2/5 and 1/5. This extension concerns classical mixtures of reset-preserving product channels and permits a local environment to implement each nonunitary link. The displayed optimizer has Choi rank at least dⁿ on n links. A closed unitary realization of that process with one bath of dimension B and no fresh local environment has Choi rank at most B². [Sharp rate and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1174)
