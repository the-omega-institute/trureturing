---
slug: moradi-rampersad-shallit-2026-binary-thue-morse-shift
bibkey: moradi2026linearsubsequences
doi: 10.48550/arXiv.2512.10017
url: https://arxiv.org/abs/2512.10017v5
triage: theorem
motivation_gids:
  - D5/S0/Automata/DFAOStateLowerBound
  - D5/S1/Words/ThueMorseDyadic
---

# Exact state counts for binary Thue–Morse shifts

## Problem

In *Complexity of Linear Subsequences of k-Automatic Sequences*, Delaram
Moradi, Narad Rampersad, and Jeffrey Shallit ask for a formula in the
shift $c$ for the exact number of states of the minimal MSD-first
automaton generating $(t(i+c))_{i\ge 0}$. Here $t$ is binary digit-sum
parity. Every finite binary word $w$ is legal, including the empty word
of value zero and arbitrary leading-zero padding. Its required output
is $t([w]_2+c)$.
[Open Problem 2](https://arxiv.org/html/2512.10017v5#Thmopenproblem2) ·
[Input convention](https://arxiv.org/html/2512.10017v5#S2.p3.1) ·
[Preregistration #44721](https://github.com/the-omega-institute/trureturing/issues/44721)

## Formula

Let $L$ be the bit length of $c$, with $L=0$ at $c=0$, and set
$M=2^L$. Let $S$ contain the floor and ceiling of $c/2^k$ for
$0\le k\le L$. For each $0\le r<M$, use $e=0$, and also use $e=1$
when $r+c\ge M$. Form a Boolean row indexed by $s\in S$ with entries

$$
B(r,e)_s =
t((r+s)\bmod M)\oplus t(r)\oplus
\bigl(e\,\mathbf{1}_{r+s\ge M}\bigr).
$$

The minimum is twice the number of distinct rows. The zero coordinate
of each row is zero. For $c=0$, the sole row is the zero row and the
minimum is two. This is a finite formula in $c$ alone. There are $M+c$
candidate pairs, since exactly $c$ residues satisfy $r+c\ge M$.
On a word RAM with words of order $L+1$ bits, a parity table and binary
radix deduplication give $O((L+1)2^L)$ time and $O(2^L)$ words of
working space. These bounds describe that evaluation algorithm.

## Proof

For a suffix of length $k$ and value $v$, the shifted parity after
a prefix of value $n$ is the xor of the parity at
$n+\lfloor(c+v)/2^k\rfloor$ and the parity of $(c+v)\bmod 2^k$.
The possible offsets are exactly $S$. At widths up to $L$, the
quotient ranges between its two endpoint values, which differ by at
most one. At greater widths it is zero or one. Zero is in $S$, and
one is in $S$ whenever $c>0$. The endpoint suffixes at each width
attain every member of $S$.

Writing $n=uM+r$ gives the normalized row $B(r,e)$ with
$e=t(u)\oplus t(u+1)$. The high prefixes $0,1,2,5$ realize all four
pairs $(t(u),t(u+1))$. Thus every row occurs with each possible
parity at offset zero. The parity at zero and the normalized row
recover the full parity profile uniquely.

The automaton starts at the profile for zero and reads out offset
$c$. Reading $b$ transforms coordinate $s$ by reading coordinate
$\lfloor(s+b)/2\rfloor$ and applying the low-bit parity.
The transformed row is the profile of $2n+b$. Every profile is
attained by some prefix. Any two distinct profiles disagree after
some suffix, so prefixes realizing them require distinct states
in every correct deterministic automaton.

## Evidence and scope

The Lean theorem `residual_eq_iff_profile_eq` proves the exact
all-suffix equivalence. The theorem `exact_state_count` proves
the size, correctness and reachability of the constructed DFAO
and the lower bound on arbitrary finite-state competitors.
[Lean](../D5/S1/Digit/ThueMorseShiftStateCount.lean) ·
[Blueprint](../Blueprint/D5/S1/Digit/ThueMorseShiftStateCount.md)

OEIS A382296 lists computed counts. Biswas's pinned theorem
`a382296_pow_two` independently gives the exact minimum
$2F_{j+3}$ at $c=2^j$, with $F_0=0$ and $F_1=1$.
[OEIS A382296](https://oeis.org/A382296) ·
[Biswas's proof](https://github.com/rnbguy/proofs/blob/16ce4723aa25449693d303600e16485884600ffc/A382296/Proof.lean#L487)

## ASSUMED-UNVERIFIED

Completeness of the literature search and publication priority remain
unverified. The stated evaluation cost gives an upper bound for the
direct formula. The least possible cost of computing just the count
remains outside the claim.
