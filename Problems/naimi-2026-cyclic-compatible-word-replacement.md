---
slug: naimi-2026-cyclic-compatible-word-replacement
bibkey: naimi2026swapping
doi: 10.48550/arXiv.2610.31967
url: https://arxiv.org/html/2610.31967v2#S8.p1
triage: theorem
motivation_gids:
  - D5/S1/Words/Forbidden/NaimiCyclicWordReplacement.result
---

# Cyclic replacement of exact word occurrences

## Problem

Ramin Naimi asks in the opening paragraph of §8 of *Swapping Compatible
Words*, arXiv:2610.31967v2, p. 33.

> It is natural to ask whether one can generalize this work to $n\geq 3$
> words instead of starting with a pair $\{p,q\}$ of compatible words.
> For example, given a sequence $(p_{0},\cdots,p_{n})$, with $p_{n}=p_{0}$,
> what can be said if $\{p_{i},p_{i+1}\}$ is compatible? Can we bijectively
> replace every $p_{i}$ inside any given word $\Omega$ with $p_{i+1}$,
> without creating any new instances of any $p_{i}$?

For the adjacent-compatibility proposal, the self-border sets agree and
the two directed border sets agree on each consecutive pair. The same
paragraph also proposes equal self-border sets and equality of the incoming
and outgoing directed border sets at each label, or equivalently a common
directed border set along all forward edges. Both tests include the closing edge.
[Versioned source](https://arxiv.org/pdf/2610.31967v2#page=33) ·
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

Section 2.1 uses a finite alphabet and finite linear words, including the
empty host. The maximum self-border length is the word's length, so equal
self-border sets force a common pattern length under either proposal.
Section 8 takes $n\ge3$, sets $p_n=p_0$ and leaves distinctness of the
pattern words unspecified. The positional reading applies the swap convention of §2.3.
The hosts have equal length and, for each label and each start, an input
occurrence is equivalent to an output occurrence of the successor label at
that start, so absence is preserved as well. The paper numbers positions
from 1. The formulas below use starts from 0. The windows are contiguous
and have no wraparound, and a start where a positive-length pattern cannot
fit contributes no event. [§2.1](https://arxiv.org/html/2610.31967v2#S2.SS1) ·
[§2.3, p. 5](https://arxiv.org/html/2610.31967v2#S2.SS3.p4.1)

## Motivation

An overlap in a host may involve any ordered pair of labels. Even when
neighboring labels satisfy both proposed conditions, a required overlap
between two other labels can disappear when both advance by one step.
The requirement that every extra occurrence be absent also constrains
positions outside the prescribed occurrences.

## Gap

The directed border tests on consecutive labels leave nonadjacent
overlaps uncontrolled. The theorem below determines the necessary and
sufficient data for a length-preserving bijection with the exact rotated
occurrence record.

- Guibas and Odlyzko's directed correlations encode suffix-prefix overlap
  data and support pattern-set avoidance enumeration. Goulden and Jackson
  developed marked-occurrence inversion. Noonan and Zeilberger give
  extensions that count by the number of occurrences of each pattern.
  [Guibas–Odlyzko](https://doi.org/10.1016/0097-3165(81)90005-4) ·
  [Goulden–Jackson](https://doi.org/10.1112/jlms/s2-20.3.567) ·
  [Noonan–Zeilberger, §2](https://arxiv.org/pdf/math/9806036)
- Bassino, Clément, Fayolle and Nicodème use position-marked clusters and
  directed extensions in their multivariate enumeration. For distinct
  equal-length patterns over an unweighted alphabet, their formulas give
  the symmetry of joint counts by label. Their generating function
  aggregates positions within each label. [Definitions 1–4 and
  Propositions 1–2](https://dmtcs.episciences.org/en/articles/3543/download)
- Dwyer and Elizalde use prescribed-to-exact position inversion for
  consecutive permutation patterns, where occurrences are defined by
  relative order. Hadjiloucas, Michos and Savvidou study exact embedding
  starts in generalized factor order, where occurrences use entrywise
  inequalities. [Dwyer–Elizalde, Definition 1.10 and Proposition 5.1](https://arxiv.org/pdf/1801.08262) ·
  [Hadjiloucas–Michos–Savvidou, §§1–3](https://arxiv.org/pdf/1611.04014v2)
- Carrigan, Hollars and Rowland describe pairing by lexicographic rank
  for equal-size avoidance classes and give a structural single-pattern
  avoidance bijection when the actual proper border words agree.
  [Introduction and Theorem 3.1](https://arxiv.org/pdf/2212.08959v2)

Project issue #33746 already states the full ordered border criterion and
the gluing and inclusion–exclusion proof, and gives a different
four-pattern counterexample. PR #33757 formalizes and freezes the
adjacent-compatibility refutation using that example. The bounded external search found related methods
in the cited sources, with priority outside the inspected sources
unverified. The original Guibas–Odlyzko full text was unavailable through
the publisher and author-archive routes used in the review. Its scope was
checked against the descriptions in Carrigan–Hollars–Rowland and Bassino
et al. [Earlier project registration](https://github.com/the-omega-institute/trureturing/issues/33746) ·
[Earlier frozen refutation](https://github.com/the-omega-institute/trureturing/pull/33757)

## Route

### Characterization

Let $A$ be a finite alphabet, $n\ge3$, and let
$p_0,\ldots,p_{n-1}\in A^m$ have common length $m>0$. Different labels
may carry the same pattern word. Put $\sigma(i)=i+1\bmod n$ and define
the full directed border set
\[
B_{ij}=\{r\in\{0,\ldots,m\}:
      \operatorname{suf}_r(p_i)=\operatorname{pre}_r(p_j)\}.
\]
Here $0\in B_{ij}$ always, and $m\in B_{ij}$ exactly when $p_i=p_j$.
For distinct patterns, the entries with $0<r<m$ therefore suffice.

For each $L\ge0$, let $U_L$ consist of all events $(i,s)$ with
$0\le s$ and $s+m\le L$. Write $R_L(w)$ for the set of events realized by
the word $w\in A^L$, with $(i,s)$ realized when its window $[s,s+m)$
equals $p_i$. There is no wraparound. On events use
$\rho(i,s)=(\sigma(i),s)$, and on sets of
events apply $\rho$ to every member.

**Theorem.** There is a length-preserving bijection $\Phi$ on all finite
words over $A$ with $R_L(\Phi(w))=\rho R_L(w)$ for every $L$ and $w\in A^L$
if and only if $B_{ij}=B_{\sigma(i),\sigma(j)}$ for every ordered pair
$i,j$. The bijection can be chosen with $\Phi^n=\mathrm{id}$. The record
equality sends each present event to its successor and each absent event
to an absent successor.

#### Necessity

Take $r>0$ in $B_{ij}$. Glue $p_i$ at start 0 to $p_j$ at start
$d=m-r$ by appending the last $d$ letters of $p_j$ to $p_i$. Their shared
letters agree, so the resulting host has length $m+d$ and realizes both
events. This includes $r=m$, in which case both labels occur at the
same start. The prescribed output has $p_{\sigma(i)}$ at 0 and
$p_{\sigma(j)}$ at $d$, which forces $r\in B_{\sigma(i),\sigma(j)}$.
Thus each set is contained in its rotated successor. The $n$ inclusions
around the rotation return to the initial set, so they are equalities.
Only forward preservation on all hosts is needed for this direction.

#### Sufficiency

Assume the full border sets are invariant. For a required set
$S\subseteq U_L$, let $C_L(S)$ be the number of words $w\in A^L$ with
$S\subseteq R_L(w)$. Each event fixes the letters at its interval.
The prescriptions are consistent precisely when every pair agrees wherever
its intervals meet. Pairwise agreement gives a single prescribed value at
each covered coordinate. With starts $s<t<s+m$ and labels $i,j$ in that
order, agreement is equivalent to $m-(t-s)\in B_{ij}$. At coincident
starts it is equivalent to $m\in B_{ij}$. Disjoint intervals impose no
agreement condition. Rotation therefore preserves consistency and leaves
the union $V_S$ of covered coordinates fixed. For a consistent $S$ the
$L-|V_S|$ uncovered letters are arbitrary, so
$C_L(S)=|A|^{L-|V_S|}$. For an inconsistent $S$ the count is zero. Thus
$C_L(S)=C_L(\rho S)$ for every $S$.

For each proposed exact record $R\subseteq U_L$ put
$F_L(R)=\{w\in A^L:R_L(w)=R\}$. Inclusion–exclusion over the events
outside $R$ gives
\[
|F_L(R)|=\sum_{T\subseteq U_L\setminus R}(-1)^{|T|}C_L(R\cup T).
\]
A word realizing $R$ contributes the alternating sum over subsets of
its extra events, which is 1 if there are none and 0 otherwise. A word
missing a required event contributes 0. The change of variables
$T\mapsto\rho T$ preserves cardinality and takes this sum to the sum
for $\rho R$. Hence the two exact fibers have equal size.

Fix a total order on $A$. Map a word to the word of the same
lexicographic rank in the fiber for its rotated record. Using
$\rho^{-1}$ gives the inverse. Taking the union of the maps at each
length gives $\Phi$. After $n$ steps the record and the rank return.
When the patterns are distinct, the length-$m$ host $p_0$ has a
singleton record of period $n$, so the permutation has order exactly
$n$.

If $0\le L<m$, then $U_L$ is empty and its sole exact record has the
whole length-$L$ fiber. Pairing that fiber with itself by rank fixes every
host. For example, for a cycle of length-two patterns, every one-letter
host and the empty host are fixed, and the occurrence requirements at
these lengths hold for the identity regardless of the border table.
When all patterns are empty, §2.1's nonempty-interval convention gives
no occurrences at any length, so the identity works separately.

### Counterexample to both proposed hypotheses

Take $A=\{0,1,2,3,4,5,6\}$ and the cycle `01, 34, 12, 56`. Rows
give the suffix owner and columns give the prefix owner.

| Suffix / prefix | `01` | `34` | `12` | `56` |
| --- | --- | --- | --- | --- |
| `01` | {0,2} | {0} | {0,1} | {0} |
| `34` | {0} | {0,2} | {0} | {0} |
| `12` | {0} | {0} | {0,2} | {0} |
| `56` | {0} | {0} | {0} | {0,2} |

The diagonal sets agree. Each adjacent set is $\{0\}$ in both directions,
including the closing edge, and all forward edge sets equal $\{0\}$.
Thus the cycle satisfies both proposals simultaneously. The host `012`
has exactly the record $\{(0,0),(2,1)\}$. Its rotated record demands
`34` at start 0 and `56` at start 1, forcing letters `4` and `5` at the
same output coordinate 1. Even these two positive requirements are
impossible.

The proposals are incomparable in general. The cycle `01, 02, 12`
has constant forward sets $\{0\}$, but `01` to `12` has the
length-one border `1` and `12` to `01` lacks it. The cycle
`01, 02, 12, 10` is adjacent-compatible, but only the closing forward
edge `10` to `01` has a positive border. Both cycles have equal
self-border sets throughout. For the printed alternative example
`01110, 10011, 11001` the self-border sets are $\{0,1,5\}$ and the
forward sets are $\{0,2\},\{0,1,2\},\{0,2\}$ in order. The extra
length-one border is `1` on `10011` to `11001`. Those printed words
fail the proposed forward-edge condition.
[Naimi, §8](https://arxiv.org/html/2610.31967v2#S8.p1)

## Falsifier

For the universal adjacency-based claim, the conflicting letters at one
coordinate of the proposed image of `012` are a falsifier. For the
characterization, a realizable required set whose rotation is inconsistent
despite invariant border sets would contradict the sufficiency step.
An overlap of a glued pair that disappeared under a valid positional
bijection would contradict necessity.

## Evidence

The frozen theorem `NaimiCyclicWordReplacement.result` proves the
literal negation of the universal adjacent-compatibility claim using
the cycle `001, 002, 011, 021` and the host `0021`. The host's two
windows `002` and `021` require successors `011` and `001`, forcing
letters 1 and 0 at coordinate 1. In this cycle the diagonal border sets
are `{0,3}` and all directed adjacent sets are `{0}`, so the same
witness also refutes the forward-edge proposal. The frozen declaration's
axiom closure is `Classical.choice`, `Quot.sound` and `propext`.
[Prior witness in #33746](https://github.com/the-omega-institute/trureturing/issues/33746) ·
[Frozen refutation in #33757](https://github.com/the-omega-institute/trureturing/pull/33757) ·
[Lean result](../D5/S1/Words/Forbidden/NaimiCyclicWordReplacement.lean)

## Triage

The rank construction uses the whole host and a chosen alphabet order.
For two positive-length patterns, compatibility is exactly border-table
invariance under their interchange, so the argument also gives a positional
involution on all finite linear hosts for a compatible pair. Theorem 28's
affix-and-bridge algorithm is an involution on $W(p,q)$. This is the class of
all finite hosts if the compatible pair has no dual tripartition, and the
class of finite hosts allowing coflips otherwise. Allowing coflips requires
every pair of affix sequences inside the host to coflip. Example 6 exhibits
a coflip failure. [Example 6](https://arxiv.org/html/2610.31967v2#Thmexample6) ·
[Lemma 19](https://arxiv.org/html/2610.31967v2#Thmtheorem19) ·
[Theorem 28](https://arxiv.org/html/2610.31967v2#Thmtheorem28)

Example 3 uses the compatible pair `123, 311` in `1232123`.
Changing only the two original occurrence intervals gives `3112311`,
creating `123` at zero-based start 2. The positional specification permits
changing the intervening letter. Bounded-radius replacement and preservation
of affix and bridge structure are stronger specifications. Section 8 also
separately asks about circular words, countable one-sided or bi-infinite
hosts with two finite patterns, and an uncountable variant with uncountable
alphabet, hosts and patterns. Those variants lie outside the finite linear
characterization. [Example 3](https://arxiv.org/pdf/2610.31967v2#page=5) ·
[§8, pp. 33–34](https://arxiv.org/pdf/2610.31967v2#page=33)

## ASSUMED-UNVERIFIED

The scoped literature search leaves external priority unverified. It had
no Semantic Scholar citation coverage or access to the original
Guibas–Odlyzko full text. [Earlier search scope](https://github.com/the-omega-institute/trureturing/issues/33746)
