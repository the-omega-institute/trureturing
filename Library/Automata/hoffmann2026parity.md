---
bibkey: hoffmann2026parity
authors: Rolf Hoffmann
year: 2026
title: "Towards New Parity Rules with Asynchronous Updating Inspired by Fatès’s Rule"
doi: null
url: https://arxiv.org/abs/2610.14026v1
claim: "Rules F and HA asynchronously flip the middle pair of a selected four-cell neighborhood according to the predicates in Sections 2 and 3.4. Section 4 measures classification time in microsteps with uniformly distributed initial configurations, and Section 4.1 asks whether their average classification times are exactly the same."
strata_touched:
  - D5/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation
license: citation-only
triage: anchor
---

# Towards New Parity Rules with Asynchronous Updating Inspired by Fatès’s Rule

Section 2 defines a cyclic binary ring of odd length and the neighborhood
$(L,Z,R,Q)=(x_{i-1},x_i,x_{i+1},x_{i+2})$. At each microstep a uniformly
selected pair is immediately updated. Rule F complements $(Z,R)$ when
$(L\ne Z)\lor(R\ne Q)$ and keeps it otherwise. Section 3.4 defines HA by
$(L\ne Z)\lor((Z=R)\land(R\ne Q))$.

Section 4 averages the mean classification time over uniformly distributed
initial configurations and uses micro-time steps. Section 4.1 states
“Until now it is not clear whether $T_{avr}$ of F and HA are exactly the same.”

Appendix 2 gives transition counts divided by the ring size. Table 11(II)
uses rotation representatives for F at size seven, whereas Table 11(III)
also identifies mirror configurations. Table 12(II) uses rotations for HA.

## Verified locator

- URL: https://arxiv.org/abs/2610.14026v1. The source PDF is
  https://arxiv.org/pdf/2610.14026v1, Sections 2 (p. 2), 3.4 (p. 6),
  4 and 4.1 (p. 8), Tables 11(II, III) and 12(II) (pp. 20–21).
