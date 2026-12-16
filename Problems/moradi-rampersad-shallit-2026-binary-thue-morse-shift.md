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
shift $c\in\mathbb N$ for the exact number of states of the minimal
MSD-first automaton generating $(t(i+c))_{i\ge 0}$. Here $t(n)$ is the
number of ones in the binary expansion of $n$, modulo two.
Write $[w]_2$ for the value of the binary word $w$ read
most-significant digit first. Every finite binary word is legal,
including the empty word of value zero and arbitrary leading-zero
padding. Its required output is $t([w]_2+c)$.
[Open Problem 2](https://arxiv.org/html/2512.10017v5#Thmopenproblem2) ·
[Input convention](https://arxiv.org/html/2512.10017v5#S2.p3.1) ·
[Preregistration #44721](https://github.com/the-omega-institute/trureturing/issues/44721)

## Motivation

The dyadic splitting rule for Thue–Morse parity expresses a padded
binary continuation through a carry offset and a common low-bit parity.
The DFAO state lower bound turns pairwise distinguishable prefixes into
a bound on every finite competitor.
[Dyadic splitting](../D5/S1/Words/ThueMorseDyadic.lean) ·
[DFAO lower bound](../D5/S0/Automata/DFAOStateLowerBound.lean)

## Gap

The preprint gives state bounds and cites computed small-shift counts.
An exact formula for all shifts needs a description of which residuals
occur, an attaining machine, and a lower bound on every DFAO correct
on all padded words.
[Pinned source](../Library/Digit/moradi2026linearsubsequences.md)

## Route

Let $L$ be the bit length of $c$, with $L=0$ at $c=0$, and set
$M=2^L$. Let $S$ be the set of floors and ceilings of $c/2^k$ over
integers $0\le k\le L$. For each integer $0\le r<M$, use $e=0$, and
also use $e=1$ when $r+c\ge M$. Form the Boolean row $B(r,e)$ with
entries indexed by $s\in S$.

$$
B(r,e)_s =
t((r+s)\bmod M)\oplus t(r)\oplus
\bigl(e\,\mathbf{1}_{r+s\ge M}\bigr).
$$

Here $\oplus$ is XOR and the indicator selects the coordinates with a
carry. The minimum is twice the number of distinct rows. Each row is
zero at offset zero. At $c=0$ there is one row and the minimum is two.

For a suffix of length $k$ and value $v$, the shifted parity after
a prefix of value $n$ is the xor of the parity at
$n+\lfloor(c+v)/2^k\rfloor$ and the parity of $(c+v)\bmod 2^k$.
The possible offsets are exactly $S$. At widths up to $L$, the
quotient ranges between its two endpoint values, which differ by at
most one. At greater widths it is zero or one. Zero is in $S$, and
one is in $S$ whenever $c>0$. The endpoint suffixes at each width
attain every member of $S$.

Writing $n=uM+r$ gives the normalized row
$(t(n+s)\oplus t(n))_{s\in S}$. When $r+c\ge M$ use
$e=t(u)\oplus t(u+1)$. When $r+c<M$, every offset satisfies
$r+s<M$, so $e=0$ represents the same row even when the high XOR is
one. The high prefixes $0,1,2,5$ realize all four pairs
$(t(u),t(u+1))$. Thus every allowed row occurs with each possible
parity at offset zero. These two stored components recover the full
parity profile uniquely.

The automaton starts at the profile for zero and reads out offset
$c$. Reading $b$ transforms coordinate $s$ by reading coordinate
$\lfloor(s+b)/2\rfloor$ and applying the low-bit parity.
The transformed row is the profile of $2n+b$. Every profile is
attained by some prefix. Any two distinct profiles disagree after
some suffix, so prefixes realizing them require distinct states in
every finite deterministic automaton correct on all words.

## Falsifier

A shift with an independently established padded MSD-first minimum
different from twice the number of allowed distinct rows would refute
the formula. For the residual equivalence, an explicit pair of prefix
values with equal offset profiles and a disagreeing suffix, or a pair
that agrees on all suffixes but differs at an offset, would refute one
direction.

## Evidence

The Lean theorem `residual_eq_iff_profile_eq` gives the equivalence
between equality at every offset and agreement on every finite
suffix. The theorem `exact_state_count` establishes the cardinality
of the constructed state set, correctness on all finite input words,
reachability of every constructed state, and the universal lower bound
for correct finite-state competitors.
[Lean](../D5/S1/Digit/ThueMorseShiftStateCount.lean) ·
[Blueprint](../Blueprint/D5/S1/Digit/ThueMorseShiftStateCount.md) ·
[Reg bindings](../Reg/D5/S1/Digit/ThueMorseShiftStateCount.lean)

Biswas's pinned theorem
`a382296_pow_two` independently gives the exact minimum
$2F_{j+3}$ at $c=2^j$, with $F_0=0$ and $F_1=1$.
[Biswas's proof](https://github.com/rnbguy/proofs/blob/16ce4723aa25449693d303600e16485884600ffc/A382296/Proof.lean#L487)

## Triage

- **Proved.** A continuation can probe exactly the floor and ceiling
  carry offsets, and the low-bit contribution cancels when comparing
  two prefixes. The parity at zero and the deduplicated normalized row
  describe all reachable residuals. Both zero-offset parities occur
  with each row, giving the factor of two. The resulting exact minimum
  applies to every natural shift in the padded binary MSD-first model.
- **Computed.** For all 256 shifts $0\le c\le255$, the formula agrees
  with partition refinement on a separate DFAO storing the low
  residue and the two adjacent high parities. All 256 also agree with
  OEIS A382296. The zero shift gives two states, and shifts
  $2^0,\ldots,2^7$ give $4,6,10,16,26,42,68,110$ states.
  [OEIS A382296](https://oeis.org/A382296)
- **Evaluation bound.** There are $M+c$ candidate pairs. With
  $O(L+1)$-bit words of sufficient width to store a row, a parity
  table and binary radix deduplication evaluate the formula in
  $O((L+1)2^L)$ time and $O(2^L)$ working words. This cost accounts
  for at most $2(L+1)$ coordinates per row and depends exponentially
  on the shift's bit length.
- **Unresolved.** Optimal evaluation complexity and transfer to other
  input conventions are outside the settled claim.

## ASSUMED-UNVERIFIED

Completeness of the literature search and publication priority remain
unverified.
