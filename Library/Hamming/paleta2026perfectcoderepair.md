---
bibkey: paleta2026perfectcoderepair
authors: Leonard M. Paleta
year: 2026
title: "Maximum Edge Repair Costs of Perfect Codes in Graphs"
doi: 10.48550/arXiv.2611.41121
url: https://arxiv.org/pdf/2611.41121v1#page=19
claim: "Problem 57 asks for a characterization of equal finite repair extrema and whether their spread is unbounded on connected fully edge-repairable graphs."
strata_touched:
  - D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread
license: citation-only
triage: anchor
---

## Verified locator

DOI: 10.48550/arXiv.2611.41121

Versioned PDF, printed p. 19: https://arxiv.org/pdf/2611.41121v1#page=19

The title on the PDF is *Maximum Edge Repair Costs of Perfect Codes*. The
arXiv abstract page and DOI metadata append *in Graphs*. Problem 57 reads:

> Characterize the connected graphs with $R_{\min}(\Gamma)=R_{\max}(\Gamma)<\infty$, and determine whether $\sigma_R(\Gamma)$ is unbounded among connected fully edge-repairable graphs.

Pages 1–2 define a perfect code by one member per closed neighborhood. The
single-edge repair cost minimizes symmetric difference over all perfect codes
of the graph with that edge deleted. An empty repair family has infinite cost.
The maximum over edges is then minimized or maximized over initial codes.
The standing assumptions are finite simple graphs with at least one edge and
at least one perfect code. Full edge repairability ensures finite extrema.

Theorem 42, p. 15, applies to a regular graph of degree at least two admitting
a perfect code. The codes after deleting $uv$ are precisely the original codes
avoiding both endpoints. Corollary 43, p. 16, expresses each finite cost by
maximizing overlap and bounds any finite worst cost between $2$ and
$2|V|/(d+1)$. The cyclic family realizes both limits at degree four.
