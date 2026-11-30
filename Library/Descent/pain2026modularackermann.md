---
bibkey: pain2026modularackermann
authors: Jean-Christophe Pain
year: 2026
title: "Modular Ackermann maps and hierarchical structures"
doi: 10.48550/arXiv.2603.25677
url: https://arxiv.org/html/2603.25677v2#S2.Thmtheorem5
claim: "Conjecture 2.5 asks for an absorption threshold at most k for every depth at least three in the modular Ackermann recursion modulo two to the k, for k at least three."
strata_touched:
  - D5/S3/Arith/Congruence/PainAckermann
license: citation-only
triage: anchor
---

# Modular Ackermann maps and hierarchical structures

## Verified locator

- DOI: https://doi.org/10.48550/arXiv.2603.25677
- arXiv HTML v2: https://arxiv.org/html/2603.25677v2#S2.Thmtheorem5

- Definition 2.1 gives the recurrence on natural depth and input at a fixed integer modulus $N\ge 2$. Depth zero increments and takes a residue. A positive-depth row starts at the preceding row evaluated at one, then repeatedly applies that preceding row. [Definition 2.1](https://arxiv.org/html/2603.25677v2#S2.Thmtheorem1)
- Conjecture 2.5 asks whether, for $k\ge3$ and every depth $m\ge3$, the row modulo $2^k$ takes the constant value $2^k-3$ from some natural threshold $\tau(m,k)\le k$ onward. [Conjecture 2.5](https://arxiv.org/html/2603.25677v2#S2.Thmtheorem5)

## Input convention

The input ranges over all naturals. Remark 2.1 gives $A_{16}(3,0)=5$ and $A_{16}(3,16)=13$. The recursion applies the lower row to intermediate values, as specified by Definition 2.1. [Section 2](https://arxiv.org/html/2603.25677v2#S2)

## Related literature

The bounded literature review identified Froemke and Grossman's *A mod-n Ackermann Function, or What's So Special About 1969?*, American Mathematical Monthly 100 (1993), 180–183, as related work on eventual stabilization in depth. The predecessor's precise hypotheses and bounds and priority for this threshold result remain unverified.
