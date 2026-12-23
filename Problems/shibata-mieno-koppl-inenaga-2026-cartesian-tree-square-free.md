---
slug: shibata-mieno-koppl-inenaga-2026-cartesian-tree-square-free
bibkey: shibatamienokopplinenaga2026squarefreeness
doi: null
url: https://arxiv.org/abs/2607.00674v2
triage: theorem
motivation_gids:
  - D5/S1/Words/ThueMorseDyadic.dyadic_block
---

# Binary Cartesian-tree squares at threshold four

## Problem

Hiroki Shibata, Takuya Mieno, Dominik Köppl and Shunsuke Inenaga, *Relaxation of Square-Freeness*, arXiv:2607.00674v2 [math.CO], give `?` in Table 1 for the binary Cartesian-tree cell with alphabet size $\sigma=2$ and threshold $\ell=4$. Table 2 gives a waved $\infty$ for the same cell, denoting a conjecture based on experiments. The question is whether a one-sided infinite binary word has different ordered tree shapes for the adjacent length-$h$ factors at every start and every $h\ge4$. The Cartesian-tree convention of Park et al. chooses the leftmost minimum at each root. [Tables 1 and 2](https://arxiv.org/pdf/2607.00674v2) · [Park et al., Section 2](https://doi.org/10.4230/LIPIcs.CPM.2019.16)

## Motivation

Table 1 gives a maximum binary word length of 29 at threshold three. Together with the infinite witness at threshold four, this makes four the least threshold for infinite binary avoidance under the leftmost-minimum convention, using the paper's finite maximum. [Table 1](https://arxiv.org/pdf/2607.00674v2)

## Gap

The candidate $\psi(\varphi^\omega(a))$ applies the code $\psi(a)=0000$, $\psi(b)=0101$, $\psi(c)=1111$ to the paper's fixed point for $\varphi(a)=abc$, $\varphi(b)=ac$, $\varphi(c)=b$. Its prefix begins `000001011111`. At start $i=2$ and half-length $h=4$, the factors `0001` and `0111` are both nondecreasing and have the same four-node right-chain tree. [Counterexample](https://github.com/the-omega-institute/trureturing/issues/36903#issuecomment-7296355594)

The 5-uniform encoding is $C(0)=00011$, $C(1)=00101$, $C(2)=01100$, applied to an infinite ternary square-free word. A second proposed witness uses the fixed point of $a\mapsto ab$, $b\mapsto ca$, $c\mapsto cB$, $B\mapsto ac$ and the 4-uniform code $a\mapsto0101$, $b\mapsto1111$, $c\mapsto0110$, $B\mapsto1111$.

## Route

For a binary factor of fixed length with an internal descent `10`, its tree records the prefix through the zero at the last descent. The remaining suffix contributes a right chain. If there is no internal descent, the whole tree is a right chain. Equal trees also agree on corresponding inorder subintervals by deleting extreme nodes. The finite cases $h=4,5,6$ are checked for all 18 square-free ternary words of length four and all five code phases, giving 90 comparisons at each half-length and no equal trees.

For $h\ge7$, compare the length-seven prefixes of two candidate halves. The 12 ternary triples with unequal adjacent letters and the five code phases give 60 inputs. The sets of tree shapes for distinct phases are disjoint, with 3, 3, 6, 6 and 5 shapes respectively. Equal trees therefore force equal phases, so $h=5k$. Partition each half into length-five windows. At phases 0, 1, 2 and 3 the window tree identifies the first source letter of its two-letter block. At phase 4 it identifies the second source letter. The decoding check uses all nine ordered source pairs at each phase, including six unequal pairs and three equal pairs. Equality of the two half trees consequently gives two equal adjacent source blocks of length $k$, contradicting ternary square-freeness.

Take the Thue–Morse bit $m_i$ to be the parity of the binary digit sum of $i$ and set $s_i=1+m_{i+1}-m_i$. A square of half-length $p$ in $s$ makes $m_{i+p+j}-m_{i+j}$ constant for $0\le j\le p$. The two endpoints force twice that constant into $[-1,1]$, so it vanishes and gives a period-$p$ overlap in $m$. The bit recurrence $m_{2j}=m_j$ and $m_{2j+1}=1-m_j$ excludes every positive overlap period. An odd period forces alternation and contradicts equality at the shift. An even period descends to half the period on one parity class. Thus $s$ is square-free and $C(s)$ is an infinite binary witness.

The width-four argument uses the same leftmost-minimum semantics. A 64-bit block context covers $4\le h\le31$. A descent in every length-nine factor reduces longer tree comparisons to an equal prefix and two nondecreasing tails, with eight possible tail lengths.

## Falsifier

For the 5-uniform route, a falsifier is an equal-tree pair at any start and half-length $h\ge4$, or a ternary source square in the claimed source. The lifting argument fails if two different phases share a shape or if a window tree fails to identify the stated source letter at its phase.

## Evidence

The exact source is arXiv:2607.00674v2. Its Table 1 cell $(\sigma,\ell)=(2,4)$ is `?`; the same Table 2 cell is $\infty$ with a waved line. [Shared Library note](../Library/Automata/shibatamienokopplinenaga2026squarefreeness.md)

`CartesianCode.shibata_binary_witness` gives a word indexed by the natural numbers and proves the inequality for every start and every half-length $h\ge4$. The issue proof includes a runnable finite replay for the window checks. [Lean source](../D5/S1/Words/Cartesian/SquareFreeCode.lean) · [Proof and finite replay](https://github.com/the-omega-institute/trureturing/issues/36903#issuecomment-7296512780)

The paper's prior-art references include Park et al., *Cartesian tree matching and indexing* (CPM 2019), which supplies the matching model and leftmost tie convention, and Entringer et al. (1974) and Rampersad, Shallit and Wang (2005), which concern ordinary binary large-square avoidance. Shallit's 2003 large-square constructions, Ilie–Ochem–Shallit's generalized repetition threshold, Rumyantsev's bound and Badkobeh–Crochemore's morphism were checked as related methods. The bounded arXiv, Crossref and repository searches found no prior all-position Cartesian-tree avoidance result for this cell. This is a bounded screen, not an exhaustive priority claim.

## Triage

The 5-uniform proof gives an explicit infinite binary witness for the exact threshold $h\ge4$. The corresponding Lean declaration is currently unfrozen.

## ASSUMED-UNVERIFIED

Priority outside the bounded literature screen and an independent replay of the separate width-four automaton certificate remain unverified here.
