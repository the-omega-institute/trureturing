---
bibkey: zhenglu2026clockorder
authors: Jiming Zheng, Zhiyue Lu
year: 2026
title: Kinetic and Clock Uncertainty Relations in General Non-Markovian Jump Dynamics
doi: 10.48550/arXiv.2611.41900
url: https://arxiv.org/abs/2611.41900v1
claim: The time-dilation Fisher informations of timestamped paths, untimed sequences and unordered channel counts obey an exact hierarchy.
strata_touched: []
license: citation-only
triage: anchor
---

# Timing information retained by untimed renewal records

Zheng and Lu define untimed sequences and the count record with both endpoints in Eq. (8). Eq. (14) gives the conditional score variance lost by discarding order. Their conclusion asks how dynamics can encode timing information in event sequences. The experimental companion tests the advantage of sequence clocks in settings with persistent memory. [Clock bounds](https://arxiv.org/html/2611.41900v1) · [Experimental companion](https://arxiv.org/html/2611.41898v1)

For a stationary finite marked semi-Markov chain, adding the first edge to counts and endpoints retains all the timing information of the untimed record. The first stationary residual density is the only position-sensitive factor in the convolution for a word. Counts alone have the same Fisher information at all durations exactly when (1/Lₑ(s)−1)/μₑ agrees across outgoing edges, where Lₑ is the conditional dwell transform and μₑ its mean. Oppositely concatenated return cycles prove necessity. The equivalent geometric-sum condition allows edge-dependent exponential rates, while a star with one Erlang dwell gives a strict small-time gap. [Analytic proof and Lean target](https://github.com/the-omega-institute/trureturing-requests/issues/1192)

Esposito and Lindenberg give the stationary residual kernel and timed path likelihood. Prech et al. use commuting waiting-time convolutions for the Markov sufficiency result. [Residual kernel](https://arxiv.org/pdf/0802.0699v2) · [Markov count sufficiency](https://arxiv.org/html/2406.19450#S2.SS3)

Wang and Qian characterize reversibility of stationary semi-Markov dynamics with direction-time independence and detailed balance. Their direction-time condition implies the timing criterion. Conditioned on counts and endpoints, the first mark bounds the additional Bayesian timing information by the bit capacity of that mark. This bound uses the record alphabet and remains separate from the local Fisher information used by the physical clock. [Semi-Markov reversibility](https://doi.org/10.1063/1.2432065)

For phase-type dwell laws, a uniform derivative estimate for the tilted convolution proves a bounded loss of Fisher information on discarding the first edge. Both long-time rates equal the reciprocal of the stationary edge-rate-weighted sum of conditional dwell variances. A five-state reversible microscopic model gives a positive extensive gain after the three interior states are merged. The full untimed record resolves endpoint switches and has rate 9/7, while visible directed counts with endpoints have rate 72/59. This computes the exact Fisher-rate difference 27/413 at fixed rates. Macieszczak gives the antecedent semi-Markov clock variance scale. [Clock variance](https://arxiv.org/html/2407.09839) · [Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1192)
