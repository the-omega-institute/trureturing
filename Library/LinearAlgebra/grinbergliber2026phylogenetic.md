---
bibkey: grinbergliber2026phylogenetic
authors: Grinberg, Darij and Liber, Benjamin
year: 2026
title: Positive Greedoids from Concave Phylogenetic Functions
doi: 10.48550/arXiv.2612.02365
url: https://arxiv.org/abs/2612.02365v1
claim: Questions 6.1 and 6.2 ask respectively for a linking greedoid representation and a field-size or characteristic bound for a Gaussian elimination representation of cardinality-wise maximizers.
strata_touched:
  - D5/S0/Certificates/Combinatorics/GrinbergLiberStrictLinkingRefutation
  - D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Representation
license: citation-only
triage: anchor
---

# Grinberg and Liber on linking representations

## Verified locator

See the [version 1 abstract](https://arxiv.org/abs/2612.02365v1)
([DOI 10.48550/arXiv.2612.02365](https://doi.org/10.48550/arXiv.2612.02365)).

Section 6, Question 6.1, asks whether the greedoid of cardinality-wise maximizers is a linking greedoid and cites §IV.2.15 of Korte, Lovász and Schrader's *Greedoids* for the definition. Section 1, Example 1.2, supplies the tree with root children u and v and the two leaf groups {a, b} and {c, d}. The objective is the number of groups met by the selected set. [Question 6.1](https://arxiv.org/html/2612.02365v1#S6.Thmtheorem1) · [Example 1.2](https://arxiv.org/html/2612.02365v1#S1.Thmtheorem2)

The public excerpts of *Greedoids* §IV.2.15, p. 53, and §IX.4, p. 137, specify feasible subsets of the full vertex set and node-disjoint directed linkages to the ordered terminal prefix. The complete typeset pages were unavailable. For the convention allowing zero-edge paths, see Fink and Olarte, Definition 7.2 and Proposition 7.3, on strict gammoids. [Textbook chapter](https://doi.org/10.1007/978-3-642-58191-5_4) · [Public excerpts](https://books.google.com.sg/books?id=IeDrCAAAQBAJ&pg=PA53&dq=%22linking+greedoid%22+%22node-disjoint%22) · [Fink and Olarte](https://arxiv.org/pdf/1903.08288v3#page=40)

## Representation with auxiliary vertices

Grinberg and Liber's Theorem 1.1 represents the feasible sets by the supports of a totally nonnegative complete flag. Boretsky's Theorem 1.1 identifies flags with all nonnegative Plücker coordinates with the totally nonnegative complete flag variety. For the cell containing the flag, Definition 4.22 gives a directed graph and Theorem 4.25 identifies nonzero Plücker coordinates with vertex-disjoint path families from the corresponding prefix of primed sources to the ground-set vertices. The empty subset uses the empty path family. Reversing the arrows gives paths from the chosen ground elements to the terminal prefix in a network that can contain additional vertices. Olarte's §7 distinguishes this flag gammoid model from the strict case with ground set equal to the vertex set. [Grinberg and Liber](https://arxiv.org/html/2612.02365v1#S1.Thmtheorem1) · [Boretsky](https://doi.org/10.5802/alco.511) · [Olarte](https://arxiv.org/pdf/2302.10171v1#page=25)

## Field-size question

Section 6, Question 6.2, asks for a bound on the field size or characteristic guaranteeing a Gaussian elimination greedoid. Section 1 defines the finite rooted tree, a possibly proper or empty subset of its leaves, an arbitrary totally ordered abelian group, the finite-domain concavity condition (1), the original score (2) and its cardinality-wise strictly increasing transform (3). Theorem 1.1 uses a rational matrix and Proposition 4.1 establishes the minor orders using positivity. Section 5 uses valued elimination to obtain the final stalactic minors. The paragraph immediately preceding Question 6.2 suggests that the number of selected leaves might suffice as a field-size bound. [Version 1, §1](https://arxiv.org/html/2612.02365v1#S1) · [Proposition 4.1](https://arxiv.org/html/2612.02365v1#S4.Thmtheorem1) · [§5](https://arxiv.org/html/2612.02365v1#S5) · [Paragraph preceding Question 6.2](https://arxiv.org/html/2612.02365v1#S6.p2) · [Question 6.2](https://arxiv.org/html/2612.02365v1#S6.Thmtheorem2)

## Prior results relevant to Question 6.2

Grinberg, *The Bhargava greedoid as a Gaussian elimination greedoid*, Electronic Journal of Combinatorics 31(2), 2024, Theorem 3.1, proves the bound $|K|\ge |E|$ for a finite $V$-ultra triple $(E,w,d)$. Theorem 4.7 sharpens this to the maximum clique size in that setting. Sections 2 and A of the primary source place the ultrametric perimeter within the broader class of transformed concave phylogenetic functions. Grinberg and Liber's Theorem 1.1 represents the broader class over $\mathbb Q$. Their FPSAC extended abstract, *Divisibility, Phylogenetics, and Positive Greedoids*, pp. 2–3, also states the rational result and leaves a quantitative characteristic bound for further study. [Grinberg 2024](https://doi.org/10.37236/11222) · [Grinberg 2024, arXiv v5, §§3–4](https://arxiv.org/pdf/2001.05535v5) · [Primary source, §2](https://arxiv.org/html/2612.02365v1#S2) · [FPSAC extended abstract](https://darijgrinberg.gitlab.io/algebra/fps27gre-shortened.pdf)

## Signed path minors and the field bound

Write $n=|X|$ and, for $n>0$, label the columns of Grinberg and Liber's rational matrix by $[n]$. Its full determinant is nonzero because $X$ maximizes in its own layer. Its first $k$ rows define a complete flag with nonnegative Plücker coordinates, whose supports are the maximizing sets. Boretsky, *Totally nonnegative tropical flags and the totally nonnegative flag Dressian*, Algebraic Combinatorics 9(5) (2026), pp. 1339–1403, Theorem 1.1 and Theorem 4.11 (the Marsh–Rietsch parametrization), put this flag in a cell $\mathcal R_{v,w}^{>0}$. Theorem 4.25 identifies its support in rank $k$ with the sink sets of vertex-disjoint paths from $[k]'$. [Grinberg and Liber, Theorem 1.1](https://arxiv.org/html/2612.02365v1#S1.Thmtheorem1) · [Boretsky](https://doi.org/10.5802/alco.511)

Use one indeterminate $a_e$ for each vertical edge of Boretsky's cell network. All other edges carry the fixed weights $1$ or $-1$. Let $N(a)$ be the $n\times n$ matrix whose $(i,j)$ entry sums the products of weights of directed paths from $i'$ to $j$. The signed Lindström–Gessel–Viennot formula in Corollary 3.9, equation (5), expands $P_J(a)=\det N(a)_{[|J|],J}$ in vertex-disjoint path families. Each family uses any given edge at most once, and Lemma 4.30 shows that the set of vertical edges determines the family. Thus each term is a distinct squarefree monomial with coefficient $\pm1$, with the sign made positive by Boretsky's weighting and Lemma 4.30. These are identities over $\mathbb Z[a]$. A nonempty family of terms therefore gives a nonzero polynomial over every field, including characteristic two. A sink set with no such paths gives the identically zero polynomial. [Boretsky, §3.2, Theorem 3.8 and Corollary 3.9, pp. 1346–1347, and §4.3, Definitions 4.22 and 4.26, Proposition 4.28, Lemma 4.30, pp. 1353–1358](https://doi.org/10.5802/alco.511)

Let $m$ be the number of supported nonempty subsets of $X$. Their product $\prod_J P_J$ is nonzero over the given field and has degree at most $m$ in each variable. If $|F|\ge m+1$, choose $m+1$ field elements per variable. Alon's product-grid lemma gives one assignment on which the product is nonzero. Hence the same specialized matrix realizes every rank at once. Since $m\le 2^n-1$, the bound $|F|\ge 2^n$ suffices. The empty minor is $1$. If there are no selected leaves, use the empty matrix. An empty variable set also poses no restriction because the product is then a nonzero constant. The pinned Mathlib statement of the grid lemma is `MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`. [Alon, *Combinatorial Nullstellensatz*, Combinatorics, Probability and Computing 8 (1999), pp. 7–29, Lemma 2.1](https://doi.org/10.1017/S0963548398003411)

The previous works supply the rational flag, the signed networks and the grid lemma. The explicit $2^n$ consequence above combines them. The Lean proof independently replaces the positive Vandermonde factors in Grinberg and Liber's Proposition 4.1 with generic mixing matrices. Distinct matching monomials separate the Cauchy–Binet terms and give a coefficient of one and multiaffinity at each minimum exponent. After a common specialization, Hahn valuation, elimination and residue recover the same support over the original field. [Grinberg and Liber, Proposition 4.1 and §5](https://arxiv.org/html/2612.02365v1#S4.Thmtheorem1) · [Checked endpoint](../../D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Representation.lean)

## Bounded prior-resolution evidence

The accessible copies of arXiv:2612.02365v1, the FPSAC extended abstract, Grinberg (2024), Boretsky (2026) and Olarte (§7, arXiv:2302.10171v1) contain no explicit statement of the $2^{|X|}$ bound for the full phylogenetic class. The bound follows from the cited literature as above. The cached arXiv listing and Grinberg's research bibliography and announcements list the preprint and extended abstract. The exact OpenAlex work snapshot updated on 4 December 2026 reports zero indexed citations. The priority of an explicit statement remains undetermined. [arXiv version history](https://arxiv.org/abs/2612.02365v1) · [Grinberg's announcements](https://darijgrinberg.gitlab.io/new.html) · [OpenAlex W7242117943](https://openalex.org/W7242117943) · [Olarte, §7](https://arxiv.org/pdf/2302.10171v1#page=25)

Live literature queries were unavailable because network name resolution failed. Whether another source previously stated the explicit bound remains unverified. [Issue #42780](https://github.com/the-omega-institute/trureturing/issues/42780)
