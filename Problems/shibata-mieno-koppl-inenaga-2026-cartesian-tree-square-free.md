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

Hiroki Shibata, Takuya Mieno, Dominik Köppl and Shunsuke Inenaga, *Relaxation of Square-Freeness*, arXiv:2607.00674v2 [math.CO] (14 July 2026), leave the binary Cartesian-tree cell with alphabet size $\sigma=2$ and threshold $\ell=4$ open in Table 1. The same cell is marked $\infty$ with a waved line in Table 2, which denotes a conjectural infinite construction. Their Cartesian tree recursively chooses the leftmost minimum of each interval as root and compares ordered shapes. The question is whether a one-sided infinite binary word has different trees for the adjacent length-$h$ factors at every start and every $h\ge4$.

## Motivation

This is the first open binary Cartesian-tree cell at the paper's displayed threshold. It asks for an all-position, all-length construction under a tie-sensitive equivalence relation. The supplied construction also connects this cell with square-free ternary words and with finite-state methods for morphic words.

## Gap

The pre-probe candidate was the paper's coding $\psi(\varphi^\omega(a))$, where $\varphi(a)=abc$, $\varphi(b)=ac$, $\varphi(c)=b$ and $\psi(a)=0000$, $\psi(b)=0101$, $\psi(c)=1111$. Its prefix begins `000001011111`. At start $i=2$ and half-length $h=4$, the factors are `0001` and `0111`; both are nondecreasing and therefore have the same four-node right-chain tree under the leftmost-minimum rule.

The newer 5-uniform encoding is $C(0)=00011$, $C(1)=00101$, $C(2)=01100$, applied to an infinite ternary square-free word. A separate newer route uses the fixed point of $a\mapsto ab$, $b\mapsto ca$, $c\mapsto cB$, $B\mapsto ac$ and the 4-uniform code $a\mapsto0101$, $b\mapsto1111$, $c\mapsto0110$, $B\mapsto1111$. These are distinct from the failed pre-probe candidate.

## Route

The supplied 5-uniform proof gives the following complete lifting. For a binary factor $w$, recursively splitting at the leftmost minimum shows that its shape is determined by the prefix through the zero at the last internal descent `10`; after that point the remaining suffix is a right chain. Conversely this prefix reconstructs the shape. The finite cases $h=4,5,6$ are checked for all 18 square-free ternary words of length four and all five code phases, giving 90 comparisons at each half-length and no equal trees.

For $h\ge7$, compare the length-seven prefixes of two candidate halves. The 12 ternary triples with unequal adjacent letters and the five code phases give 60 tree fingerprints, and all fingerprints are distinct across phases. Equal trees therefore force equal phases, so $h=5k$. Partition each half into length-five windows. At phases 0, 1, 2 and 3 the window tree identifies the first source letter of its two-letter block. At phase 4 it identifies the second source letter. Equality of the two half trees consequently gives two equal adjacent source blocks of length $k$, contradicting ternary square-freeness.

Take $m_i$ to be the parity of the binary digit sum of $i$ and $s_i=1+m_{i+1}-m_i$. The recurrence $m_{2j}=m_j$ and $m_{2j+1}=1-m_j$ proves that $s$ is square-free. An odd putative period would force alternating adjacent bits and then contradict equality at the period shift. An even period descends to half the period on one parity class. Equivalently, equality of $s$ at a shift would make $m_{i+h+j}-m_{i+j}$ constant for $0\le j\le h$; the two endpoints force this constant to be zero, producing the excluded Thue–Morse overlap. Thus $C(s)$ is an infinite binary witness.

The independent automaton route uses the same leftmost-minimum semantics. It decodes a binary tree along its right spine, retaining each preceding run of ones and replacing only the terminal run by zeros. A 64-bit block context checks all short cases through $h=31$. For $h\ge32$, the last descent lies within the final eight positions, so the exact predicate is a finite disjunction over tail lengths $t=0,\ldots,7$. The independently rebuilt projected automata have, for $t=0,\ldots,7$, respectively 0, 0, 0, 22, 48, 58, 68 and 76 accepting states, and the recorded products contain 0, 0, 0, 52, 101, 149, 197 and 244 states. Every recorded product state rejects. This route supplies an independent all-position certificate for its separate morphic encoding.

## Falsifier

For the 5-uniform route, a falsifier is an equal-tree pair at any start and half-length $h\ge4$, or a ternary source square in the claimed source. The short and phase tables are finite certificates, while the lifting argument is invalid if a phase fingerprint is reused or if a window tree fails to identify the stated source letter.

## Evidence

The exact source is arXiv:2607.00674v2. Its Table 1 cell $(\sigma,\ell)=(2,4)$ is `?`; the same Table 2 cell is $\infty$ with a waved line. [Shared Library note](../Library/Automata/shibatamienokopplinenaga2026squarefreeness.md)

The supplied standalone Lean file `CartesianCode.lean` compiled with Lean 4.35.0 using `lean -j 1 -M 4096 CartesianCode.lean`. The reported axioms for `CartesianCode.shibata_binary_witness` are `propext`, `Classical.choice` and `Quot.sound`. The finite replay reports 8191 binary words for the structural check, 60 length-seven phase checks and 90 comparisons for each of $h=4,5,6$.

The paper's prior-art references include Park et al., *Cartesian tree matching and indexing* (CPM 2019), which supplies the matching model and leftmost tie convention, and Entringer et al. (1974) and Rampersad, Shallit and Wang (2005), which concern ordinary binary large-square avoidance. Shallit's 2003 large-square constructions, Ilie–Ochem–Shallit's generalized repetition threshold, Rumyantsev's bound and Badkobeh–Crochemore's morphism were checked as related methods. The bounded arXiv, Crossref and repository searches found no prior all-position Cartesian-tree avoidance result for this cell. This is a bounded screen, not an exhaustive priority claim.

## Triage

`theorem`; the source cell is an open conjectural entry, and the supplied 5-uniform proof gives an explicit infinite binary witness for the exact threshold $h\ge4$. The independent automaton route reaches the same existential target with a different encoding and certificate architecture. The standalone file and its finite replay are evidence for this dossier and are not a frozen project declaration.

## ASSUMED-UNVERIFIED

The proof and compilation receipts were supplied in the task workspace and replayed here. The project tree already contains unrelated untracked work, so the repository-wide Scribe content check was not run. The prior-art search is limited to the cited paper, its proceedings version, the listed related papers, arXiv, Crossref and repository paths inspected for this dossier.
