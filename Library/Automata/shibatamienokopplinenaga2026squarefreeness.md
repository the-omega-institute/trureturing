---
bibkey: shibatamienokopplinenaga2026squarefreeness
authors: Hiroki Shibata, Takuya Mieno, Dominik Köppl, and Shunsuke Inenaga
year: 2026
title: "Relaxation of Square-Freeness"
doi: null
url: https://arxiv.org/abs/2607.00674v2
claim: "arXiv:2607.00674v2 leaves the binary Cartesian-tree cell (sigma=2, ell=4) open in Table 1 and marks it conjecturally infinite in Table 2; the supplied 5-uniform construction gives an explicit infinite witness with leftmost-minimum trees."
strata_touched:
  - D5/S1/Words/ThueMorseDyadic.dyadic_block
license: citation-only
triage: anchor
---

# Shibata et al. on binary Cartesian-tree square-freeness

## Verified locator

Section 2 defines the ordered Cartesian tree using the leftmost minimum. Tables 1 and 2 give the binary cell at half-length four and the ternary cell at half-length three. The waved infinity in Table 2 designates the conjectured infinite length. [arXiv v2](https://arxiv.org/abs/2607.00674v2)

## Source and exact cell

The primary source is Hiroki Shibata, Takuya Mieno, Dominik Köppl and Shunsuke Inenaga, *Relaxation of Square-Freeness*, arXiv:2607.00674v2 [math.CO], revised 14 July 2026. In the Cartesian-tree section, Table 1 gives `?` for the binary cell $\sigma=2$, $\ell=4$. Table 2 gives $\infty$ in the same binary $\ell=4$ cell with a waved line, and the caption says that a waved line is a conjectured result based on experiments. A Cartesian tree is ordered by recursively choosing the leftmost minimum on ties. The target is an infinite one-sided binary word whose adjacent factors of every length $h\ge4$ have different ordered tree shapes.

## Pre-probe chronology

The original registered candidate was $\psi(\varphi^\omega(a))$ with

```text
phi(a)=abc, phi(b)=ac, phi(c)=b
psi(a)=0000, psi(b)=0101, psi(c)=1111.
```

Its prefix starts `000001011111`. At zero-based start 2 and $h=4$, the adjacent factors are `0001` and `0111`. Both are nondecreasing, so their leftmost-minimum trees are the same four-node right chain. This settles the registered candidate negatively while saying nothing about the existential problem.

The newer 5-uniform encoding is

```text
C(0)=00011, C(1)=00101, C(2)=01100.
```

It is applied to the explicit ternary source $s_i=1+m_{i+1}-m_i$, where $m_i$ is the parity of the binary digit sum of $i$. A separate independent route uses the 2-uniform substitution

```text
a -> ab, b -> ca, c -> cB, B -> ac
```

followed by the 4-uniform code `a -> 0101`, `b -> 1111`, `c -> 0110`, `B -> 1111` and a finite automaton certificate.

## Compact proof of the 5-uniform lift

For a binary word $w$, give index $j$ priority $(w_j,j)$. The interval minimum with this priority is exactly the root of the ordered Cartesian tree. On a binary word, every zero lies on the right spine. The ones immediately before a zero form its left right-chain, and the terminal ones form the final right-chain. Reading the right spine therefore recovers the word through the zero at the last internal descent, with only the terminal ones replaced by zeros. The recovered word reconstructs the same tree. Hence two equal-length binary factors have equal trees exactly when their bits agree through the later right endpoint of their last internal descent.

Let $s$ be any ternary square-free word and let $x=C(s)$. The cases $h=4,5,6$ are finite. There are 18 square-free ternary words of length four and five phases, hence 90 comparisons at each $h$. Direct leftmost-minimum recursion gives different trees in all 270 comparisons.

Now let $h\ge7$ and suppose adjacent halves of $x$ have equal trees. Their length-seven prefixes must also have equal trees. A length-seven factor beginning at phase $p\in\{0,1,2,3,4\}$ is contained in a code image of a ternary triple. The 12 triples with unequal adjacent letters give 60 cases. Direct recursion gives distinct tree fingerprints for all five phases, so the two halves begin at the same code phase. Thus $h=5k$.

Partition each half into $k$ length-five windows. At phases 0, 1, 2 and 3, the tree of a window identifies the first letter of the two source letters meeting that window. At phase 4, it identifies the second letter. These are nine unequal ordered source pairs at each phase, checked directly from the three codewords. Equal trees of corresponding windows therefore identify equal source letters at every position. The two source blocks of length $k$ are equal and adjacent, which is a square in $s$, a contradiction. This proves that $x$ avoids every Cartesian-tree square with half-length at least four.

For the explicit source, the Thue–Morse recurrence is $m_{2j}=m_j$ and $m_{2j+1}=1-m_j$. If $s$ had a period-$p$ overlap, then $m_{i+p+j}-m_{i+j}$ would be constant across the overlap. For odd $p$, the recurrence transfers every adjacent pair to the opposite parity. Equality at the shift would force all adjacent pairs to alternate, which contradicts the endpoint equality. For even $p$, restricting to one parity gives the same assertion at period $p/2$. Applying the endpoint relation at $j=0$ and $j=p$ forces the constant difference to be zero, so the resulting Thue–Morse overlap is impossible. Thus $s$ is square-free and the lift supplies an infinite binary witness.

## Independent automaton route

The second route uses the fixed point of the 2-uniform substitution above. Its binary tree decoder scans the right spine and stores whether the suffix has a descent. Stabilized letter and pair sets at substitution depth four give six allowed adjacent pairs. A 64-bit block context checks every short factor pair for $4\le h\le31$ and verifies a descent in every length-nine factor. For $h\ge32$, the last descent lies in the final eight bits, so equality is represented by one of eight tail cases $t=0,\ldots,7$, an equal prefix and two nondecreasing tails. The reconstructed projected automata have accepting-state counts `0,0,0,22,48,58,68,76` for those eight cases, and the recorded product checks contain `0,0,0,52,101,149,197,244` states. Every checked product state rejects. This is an independent certificate for a distinct morphic witness.

## Prior art and limits

Park, Amir, Landau and Park, *Cartesian tree matching and indexing* (CPM 2019, DOI `10.4230/LIPIcs.CPM.2019.16`), is the model reference and explicitly uses the leftmost minimum on ties. Entringer, Jackson and Schatz (1974) and Rampersad, Shallit and Wang (2005) treat ordinary large-square avoidance in binary words. Shallit's 2003 constructions, Ilie–Ochem–Shallit (2003), Rumyantsev (2010) and Badkobeh–Crochemore (2011) were checked for related repetition and synchronization methods. The supplied replay finds Cartesian-tree counterexamples at half-length four for the original Shallit 10-, 1560- and 252-uniform orientations, so those results do not directly settle this cell. A bounded search of the cited source, proceedings, arXiv, Crossref and repository found no earlier all-position Cartesian-tree avoidance result for $(\sigma,\ell)=(2,4)$. This is a bounded literature screen and does not assert global priority.

## Verification boundary

The standalone `CartesianCode.lean` proof compiled with Lean 4.35.0 using one thread and a 4096 MiB kernel limit. The reported axiom closure for `CartesianCode.shibata_binary_witness` is `propext`, `Classical.choice` and `Quot.sound`. The independent finite replay checked 8191 binary words for the structural prefix characterization, 60 length-seven phase cases and 90 cases for each of $h=4,5,6$. These are supplied standalone artifacts. No project D5 or frozen state was modified for this literature note.
