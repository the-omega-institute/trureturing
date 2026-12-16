---
bibkey: mitrovic2025linearfunctionposet
authors: Stefan Mitrović
year: 2025
title: Linear function of a poset
doi: 10.48550/arXiv.2504.20975
url: https://arxiv.org/abs/2504.20975v1
claim: Conjecture 5.1 concerns the Euler character of compatible families of reversing listings. Conjecture 5.3 equates the number of automorphisms with the smallest compatibility fiber size.
strata_touched:
  - D5/S3/Combinatorics/Poset/MitrovicConjectureFiveOneRefutation
  - D5/S3/Combinatorics/Poset/MitrovicConjectureFiveThreeRefutation
license: citation-only
triage: anchor
---

# Mitrović on compatible compositions

## Verified locator

Stefan Mitrović, *Linear function of a poset*, arXiv:2504.20975v1 (2025). [Version 1](https://arxiv.org/abs/2504.20975v1) · [DOI 10.48550/arXiv.2504.20975](https://doi.org/10.48550/arXiv.2504.20975)

Mitrović introduces a combinatorial Hopf algebra of posets and studies a function associated to its character. Section 2 identifies compositions with their sets of internal borders and defines linear extensions. Section 3.1 requires a compatible composition to list each consecutive block in a linear extension of the induced order. It defines a reversing listing by requiring the union of the inclusion-minimal compatible border sets to contain every internal border. The sign at a border set is indexed by its depth below the full set. Conjecture 5.1 claims that this signed sum is nonzero for every reversing listing. [Sections 2 and 2.2](https://arxiv.org/pdf/2504.20975v1#page=2) · [Section 3.1](https://arxiv.org/pdf/2504.20975v1#page=8) · [Conjecture 5.1, p. 23](https://arxiv.org/pdf/2504.20975v1#page=23)

The disjoint chains $5 <_P 3 <_P 1$ and $4 <_P 2$, listed in increasing label order, give a compatible family with three sets of size two, four of size three, and one of size four. The minimal pairs are $\{1,3\}$, $\{2,3\}$, and $\{2,4\}$. Their union is the full set of internal borders, while the Euler character is $3-4+1=0$. [Formalization](../../D5/S3/Combinatorics/Poset/MitrovicConjectureFiveOneRefutation.lean)

For longer decreasing parity chains, the compatible border sets are vertex covers of a path on the internal borders. Taking complements identifies the Euler character with the path independence polynomial at $-1$. Levit and Mandrescu, Lemma 2.3(i), give the vanishing criterion for nonempty paths. [Levit and Mandrescu, Lemma 2.3(i)](https://arxiv.org/pdf/0904.4819v1#page=4)

The bounded literature search found no published resolution of Conjecture 5.1 in the arXiv version history, the author’s follow-up, or the citation indexes consulted. [arXiv record](https://arxiv.org/abs/2504.20975) · [Author follow-up](https://arxiv.org/abs/2506.08841) · [OpenAlex](https://openalex.org/W4417172990) · [DataCite](https://api.datacite.org/dois/10.48550/arXiv.2504.20975)

Conjecture 5.3 groups all listings of a finite poset by equality of their compatible families. It asserts that the smallest group size equals the number of order automorphisms. The disjoint union of two dual three-element forks has four automorphisms and a smallest compatibility fiber of eight listings. [Conjecture 5.3, p. 24](https://arxiv.org/pdf/2504.20975v1#page=24) · [Formalization](../../D5/S3/Combinatorics/Poset/MitrovicConjectureFiveThreeRefutation.lean)
