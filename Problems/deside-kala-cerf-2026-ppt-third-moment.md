---
slug: deside-kala-cerf-2026-ppt-third-moment
bibkey: deside2026realignedmoments
doi: 10.48550/arXiv.2611.17021
url: https://arxiv.org/pdf/2611.17021v1#page=11
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment.result
---

# Deside–Kala–Cerf on third-order realignment and PPT

## Problem

In Section VI, p. 11 of *Entanglement detection from moments of the realigned state*, the authors write

> Nevertheless, it remains unknown whether, in certain situations, higher-order realignment criteria may outperform the PPT criterion.

For (D17), p. 15, the finite equal-factor question asks whether a positive-partial-transpose density matrix can satisfy $3r_1r_2-2r_3+|w_1^3-3w_1w_2+2w_3|>1$. The singular moments $r_n$ sum powers of all realignment singular values. The weak moments $w_n$ take the real part of the trace of the realignment power.
[Section VI](https://arxiv.org/pdf/2611.17021v1#page=11) · [Equation (D17)](https://arxiv.org/pdf/2611.17021v1#page=15) · [Literature note](../Library/Entropy/deside2026realignedmoments.md) · [Preregistration #35495](https://github.com/the-omega-institute/trureturing/issues/35495)

## Motivation

The question tests whether this mixed singular and weak realignment criterion can certify entanglement in a state that passes PPT.

## Gap

The separability inequality in Appendix D leaves open whether its bound holds throughout the larger class of PPT states.

## Route

Use equal local dimension four with basis labels $0,1,2,3$. Put $v=|11\rangle+|22\rangle+|33\rangle$ and let $E=\{(1,2),(2,3),(3,1)\}$. Consider the state

$$
\rho=\frac{189|00\rangle\langle 00|+2|v\rangle\langle v|+
\sum_{(i,j)\in E}(4|ij\rangle\langle ij|+|ji\rangle\langle ji|)}{210}.
$$

This is the mixture of $\tfrac{1}{10}$ of the Horodecki state $\sigma_4$ and $\tfrac{9}{10}$ of the product flag $|00\rangle\langle 00|$. Embed the qutrit basis $0,1,2$ as levels $1,2,3$ on each side. Equation (2) then places the populations of $\sigma_+$ on $E$ and those of $\sigma_-$ on the reversed cycle. In equation (4), $\alpha=4$ gives weights $2/7,4/7,1/7$ for the maximally entangled projector, $\sigma_+$ and $\sigma_-$, respectively. Each of these three matrices has entries of size $1/3$ on its support, giving the coefficients $2/210,4/210,1/210$ in the mixture.
[Horodecki et al., *Bound entanglement can be activated*, equations (2) and (4)](https://arxiv.org/pdf/quant-ph/9806058v1#page=2)

The numerator has trace 210 and is a sum of rational outer products, using $189=13^2+4^2+2^2$. Partial transposition leaves the flag and diagonal populations in place. Each cycle edge contributes the positive semidefinite block $\begin{pmatrix}4&2\\2&1\end{pmatrix}$ on the pair $|ij\rangle,|ji\rangle$.

## Falsifier

The realignment numerator has scalar flag 189, a circulant block with first row $(2,4,1)$, six entries 2 on the diagonal, and six zero coordinates. In the circulant sector its row Gram is $7I_3+14J_3$, with $J_3$ all ones. The vectors $(1,1,1)$, $(1,-1,0)$ and $(1,1,-2)$ give eigenvalues 49, 7 and 7. The actual power traces give $(w_1,w_2,w_3)=(69/70,11927/14700,56264/77175)$. The resulting (D17) value is $(4496987+107410\sqrt7)/4630500>1$ by $\sqrt7>5/2$.

## Evidence

The Lean definition `claim : Prop` states the universal PPT implication over all positive finite equal local dimensions. The kernel-checked theorem `D5/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment.result` proves its literal negation. It checks the two rational Gram factors, unit trace and row-Gram similarity for the same witness, then transports the identities to complex matrices and evaluates the realignment moments.
[Lean source](../D5/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment.lean) · [Scribe source](../Blueprint/D5/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment.scribe.cs)

## Triage

### What the settlement shows

- **Computed.** The asymmetric edge populations make the partially transposed coherence blocks positive while keeping two singular values of size $\sqrt7/210$ in the circulant sector. These contribute to a (D17) gap greater than $11251/385875$. The exact arithmetic certificate in the preregistration verifies the moment values and the gap. [Exact route](https://github.com/the-omega-institute/trureturing/issues/35495)
- **Computed.** On this witness the separate expression (D18) is $245017/308700$. The source's (D17) separability bound serves as the entanglement criterion. [Appendix D](https://arxiv.org/pdf/2611.17021v1#page=15)
- **Open here.** Whether (D18) can also separate PPT states, whether lower equal local dimensions admit a (D17) separation, and whether a separation exists in the Gaussian family considered in the paper.

## ASSUMED-UNVERIFIED

Publication priority remains unverified within the bounded search reported in the preregistration.
[Search scope](https://github.com/the-omega-institute/trureturing/issues/35495)
