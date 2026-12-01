---
bibkey: liliutianqinlui2026limitedmemorypurity
authors: Zhuohua Li, Maoli Liu, Cong Tian, Shengchao Qin, and John C. S. Lui
year: 2026
title: Optimal Sample Complexity of Purity Estimation and Purest State Identification with Limited Quantum Memory
doi: null
url: https://arxiv.org/abs/2611.36429v1
claim: Lemma 2 bounds Fisher information in the adaptive two-copy reset record. Section 5 asks how cross-source measurements and persistent quantum memory affect sample complexity.
strata_touched: []
license: citation-only
triage: anchor
---

# Purity estimation with reset quantum memory

The protocol retains a quantum register between two copies and resets it after their joint measurement. Lemma 2 bounds the Fisher information of the entire classical record for a shared Haar direction. Theorem 6 gives a sourcewise lower bound on purest-state identification when both copies in every round come from the same source. Lemma 10 gives the purity-estimation subroutine. [Primary text](https://arxiv.org/html/2611.36429v1)

Section 5 raises measurements across two different sources. Request #1051 shows that allowing different sources preserves the worst-case minimax rate at fixed confidence and with a supplied lower bound on the minimum gap. The reduction contracts the joint measurement against a known auxiliary state's instrument output while preserving the memory dimension. [Source question](https://arxiv.org/html/2611.36429v1#S5) · [Theory and proof](https://github.com/the-omega-institute/trureturing-requests/issues/1051)
