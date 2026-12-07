---
bibkey: shibatamienokopplinenaga2026squarefreeness
authors: Hiroki Shibata, Takuya Mieno, Dominik Köppl, and Shunsuke Inenaga
year: 2026
title: "Relaxation of Square-Freeness"
doi: 10.48550/arXiv.2607.00674
url: https://arxiv.org/abs/2607.00674v2
claim: "arXiv:2607.00674v2 gives question marks for the binary threshold-four and ternary threshold-three Cartesian-tree cells in Table 1 and waved infinity entries in Table 2."
strata_touched:
  - D5/S1/Words/ThueMorseDyadic.dyadic_block
license: citation-only
triage: anchor
---

# Shibata et al. on Cartesian-tree square-freeness

## Verified locator

The cited version is arXiv:2607.00674v2. The arXiv DOI identifies the preprint record. [Versioned abstract](https://arxiv.org/abs/2607.00674v2) · [arXiv DOI](https://doi.org/10.48550/arXiv.2607.00674)

In the Cartesian-tree panels, Table 1 gives `?` at $(\sigma,\ell)=(2,4)$ and $(3,3)$. Table 2 gives waved $\infty$ at both cells. Its caption says, “A waved line indicates a conjectured result based on experimental results.” Section 2 gives the half-length convention. Section 2 of Park et al., the cited source for Cartesian-tree equivalence, specifies the leftmost minimum when several positions attain the minimum. [Tables 1 and 2](https://arxiv.org/pdf/2607.00674v2) · [Park et al., Section 2](https://doi.org/10.4230/LIPIcs.CPM.2019.16)

## Binary threshold four

The binary cell asks for an infinite one-sided word whose adjacent factors of length $h$ have different ordered tree shapes for every start and every $h\ge4$.

One candidate is $\psi(\varphi^\omega(a))$, applying $\psi$ to the fixed point of the paper's $\varphi$.

```text
phi(a)=abc, phi(b)=ac, phi(c)=b
psi(a)=0000, psi(b)=0101, psi(c)=1111.
```

Its prefix starts `000001011111`. At zero-based start 2 and $h=4$, the adjacent factors are `0001` and `0111`. Both are nondecreasing, so their leftmost-minimum trees are the same four-node right chain. [Counterexample](https://github.com/the-omega-institute/trureturing/issues/36903#issuecomment-7296355594)

The 5-uniform witness uses this encoding of a square-free ternary word.

```text
C(0)=00011, C(1)=00101, C(2)=01100.
```

The source is $s_i=1+m_{i+1}-m_i$, where the Thue–Morse bit $m_i$ is the parity of the binary digit sum of $i$. [Proof and finite replay](https://github.com/the-omega-institute/trureturing/issues/36903#issuecomment-7296512780)

## Compact proof of the 5-uniform lift

For a binary word $w$, give index $j$ priority $(w_j,j)$. The interval minimum with this priority is exactly the root of the ordered Cartesian tree. On a binary word, every zero lies on the right spine. The ones immediately before a zero form a right chain in its left subtree, and the terminal ones extend the right spine. A factor with an internal descent is determined up to tree equality by its length and its prefix through the zero at its last descent. A factor with no descent is nondecreasing and has a right-chain tree. Equal trees give equal trees on corresponding inorder subintervals by deletion of extreme nodes.

Let $s$ be any ternary square-free word and let $x=C(s)$. The cases $h=4,5,6$ are finite. There are 18 square-free ternary words of length four and five phases, hence 90 comparisons at each $h$. Direct leftmost-minimum recursion gives different trees in all 270 comparisons.

Now let $h\ge7$ and suppose adjacent halves of $x$ have equal trees. Their length-seven prefixes have equal trees. A length-seven factor beginning at phase $p\in\{0,1,2,3,4\}$ fits inside the image of a ternary triple. The 12 triples with unequal adjacent letters give 60 inputs across the five phases. Their sets of shapes are pairwise disjoint across phases and contain 3, 3, 6, 6 and 5 shapes respectively. The two halves therefore start at the same phase, giving $h=5k$ for some $k\ge1$.

Partition each half into $k$ length-five windows. At phases 0, 1, 2 and 3, the tree identifies the first source letter of a two-letter context. At phase 4, it identifies the second. The check uses all nine ordered source pairs at each phase, including six unequal pairs and three equal pairs. Equal trees of corresponding windows therefore give two equal adjacent source blocks of length $k$, a square in $s$. Thus $x$ avoids every Cartesian-tree square with half-length at least four.

For the explicit source, a square of half-length $p$ in $s$ would make $m_{i+p+j}-m_{i+j}$ constant for $0\le j\le p$. The two endpoints force twice that integer constant into $[-1,1]$, so it vanishes and yields a period-$p$ overlap in $m$. The Thue–Morse bits satisfy $m_{2j}=m_j$ and $m_{2j+1}=1-m_j$. An odd overlap period forces alternation, contradicting equality at the shift. An even overlap period descends to half the period on one parity class. This rules out the overlap and proves that $s$ is square-free.

## Width-four construction

A second proposed witness uses the fixed point of $a\mapsto ab$, $b\mapsto ca$, $c\mapsto cB$, $B\mapsto ac$, coded by `0101`, `1111`, `0110` and `1111`, respectively. The argument uses adjacent length-64 block contexts for $4\le h\le31$ and a descent in every length-nine factor. At $h\ge32$, the reduction compares an equal prefix and two nondecreasing tails in eight cases.

## Prior art and limits

Park, Amir, Landau and Park, *Cartesian tree matching and indexing* (CPM 2019, DOI `10.4230/LIPIcs.CPM.2019.16`), is the model reference and explicitly uses the leftmost minimum on ties. Entringer, Jackson and Schatz (1974) and Rampersad, Shallit and Wang (2005) treat ordinary large-square avoidance in binary words. Shallit's 2003 constructions, Ilie–Ochem–Shallit (2003), Rumyantsev (2010) and Badkobeh–Crochemore (2011) were checked for related repetition and synchronization methods. The supplied replay finds Cartesian-tree counterexamples at half-length four for the original Shallit 10-, 1560- and 252-uniform orientations, so those results do not directly settle this cell. A bounded search of the cited source, proceedings, arXiv, Crossref and repository found no earlier all-position Cartesian-tree avoidance result for $(\sigma,\ell)=(2,4)$. This is a bounded literature screen and does not assert global priority.
