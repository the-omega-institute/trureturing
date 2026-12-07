---
bibkey: bagunu2026syndromecalibration
authors: Ramon Jose C. Bagunu
year: 2026
title: "Reinforcement Learning Control of Information Erasure in Quantum Error Correction"
doi: 10.48550/arXiv.2611.38575
url: https://arxiv.org/abs/2611.38575v1
claim: "The late-check advantage disappeared in two runs with a degraded middle data qubit. The experimental discussion leaves the cause open."
strata_touched: []
license: citation-only
triage: anchor
---

# Late syndrome checks, joint calibration, and reset heat

The paper reports paired comparisons between a late parity check and passive readout for a three-qubit bit-flip code. The healthy-run advantage was exploratory. In-job calibration includes idle relaxation, bare readout, and ancilla firing on known preparations. Calibrated marginal laws leave open the dependence of syndrome errors on joint terminal readout errors. [Bagunu, §§VII–VIII and Appendices A and D](https://arxiv.org/html/2611.38575v1#S8)

For a binary label with only separate conditional channels specified, the worst jointly attainable Bayes error is the best individual channel's error. This decision theorem is prior work of de Oliveira, Ishii and Lin. The paper proof linked below gives an elementary attaining coupling and identifies the exact ambiguity under stronger three-bit calibration. Even when the latent decay channel, the full terminal readout law, and every joint law of the syndrome with any two terminal bits are fixed conditional on the latent word, the parity of all three terminal bits can still correlate with the syndrome. The admissible correlations satisfy explicit positivity bounds and give a linear program for the worst calibrated Bayes error. [de Oliveira, Ishii and Lin, Theorem 1](https://arxiv.org/abs/2106.00088) · [Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1166)

Two table constructions with independent one-way relaxation preserve the stated calibration data and change the exact joint decoding gain. For a specified SWAP into fresh independent matched Gibbs cells, the entire heat law of the bath energy increments depends only on the physical syndrome law and the initial bath laws. The example therefore holds that heat law fixed. Acquiring labelled joint shots addresses the missing logical contrast. The experimental cause of the losses in the degraded batches remains open. [Exact examples and calorimetric scope](https://github.com/the-omega-institute/trureturing-requests/issues/1166)
