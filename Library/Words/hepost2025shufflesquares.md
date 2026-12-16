---
bibkey: hepost2025shufflesquares
authors: Xiaoyu He, Logan Post
year: 2025
title: "Asymptotically half of binary words are shuffle squares"
doi: 10.48550/arXiv.2512.12077
url: https://arxiv.org/abs/2512.12077v1
claim: "Section 5 asks for a general description of the fixed-word limit of the normalized probabilities of the greedy binary queue."
strata_touched:
  - D5/S3/Combinatorics/Probability/HePostGreedyQueue
  - D5/S3/Combinatorics/Probability/HePostStageLaw
  - D5/S3/Combinatorics/Probability/HePostRenewalLimit
  - D5/S3/Combinatorics/Probability/HePostExcursionStages
license: citation-only
triage: anchor
---

# He and Post, Asymptotically half of binary words are shuffle squares

## Verified locator

[arXiv v1](https://arxiv.org/abs/2512.12077v1) · [DOI 10.48550/arXiv.2512.12077](https://doi.org/10.48550/arXiv.2512.12077)

Section 2.1, equation (2.1), defines the greedy buffer update. It deletes the head on a match and appends the input bit otherwise. The discussion immediately after the example observes that the greedy buffer has at most two runs.

Proposition 2.2 in Section 2.1 gives the empty-buffer probability at time $2t$ as $2^{-2t}\binom{2t}{t}$. Equivalently, $\binom{2t}{t}$ binary input words of length $2t$ leave the greedy buffer empty.

Section 5, page 21, defines $c(w)=\lim_{t\to\infty}q_{2t+|w|}(w)/q_{2t}(\epsilon)$ for words $w$ with at most two runs and asks for a general description. Conjecture 5.5 gives the example $c(01)=\pi^2/6-1$.
