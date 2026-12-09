---
bibkey: kenyon1996fewestsquares
authors: Richard Kenyon
year: 1996
title: "Tiling a Rectangle with the Fewest Squares"
doi: 10.1006/jcta.1996.0104
url: https://arxiv.org/abs/math/9411215
claim: "Theorem 1 gives a logarithmic lower bound for coprime integer sides p < q and an integer-square tiling with a strict logarithmic additive upper bound for 1 < p < q. At p = 1 the minimum is exactly q."
strata_touched:
  - D5/S3/Quantum/TensorNetworks/BridgeGraph/SquareBlockSmallPartitions
license: citation-only
triage: anchor
---

# Fewest geometric square tiles

## Verified locator

- Theorem 1 of the [author preprint](https://arxiv.org/abs/math/9411215). [Journal version](https://doi.org/10.1006/jcta.1996.0104)

For coprime positive integer sides p < q, Theorem 1 gives the lower bound
max(q/p, log₂ q) even when square sizes may be real. For 1 < p < q, it
constructs an integer-square tiling with fewer than q/p + C log₂ p squares
for a universal constant C. At p = 1, every square has area at most one,
so at least q squares are required, and q unit squares tile the strip.

In the routing model each block is the product of two equally sized
subsets of finite index sets. Geometric integer square tiles give examples
by using consecutive indices on each side.
