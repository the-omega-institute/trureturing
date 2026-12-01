---
slug: bruda-2026-subsequence-frequency-degree
bibkey: bruda2026enumerating
doi: 10.48550/arXiv.2607.02578
url: https://arxiv.org/pdf/2607.02578v1
triage: theorem
motivation_gids:
  - D5/S1/Words/Complexity/ExactDecks/Growth/ExactDeckCore
---

# Reproduction of Schubr's maximum-degree classification for binary subsequence counts

## Problem

Glenn Bruda, *Enumerating binary words restricted by subsequence frequency*,
arXiv:2607.02578v1, §4.2, printed p. 19, asks for a complete
determination of when the degree in Theorem 1.4 attains its upper bound.
The question concerns binary words with at least two maximal constant
runs and every positive occurrence count.
[Original §4.2](https://arxiv.org/pdf/2607.02578v1#page=19) ·
[Theorem 1.4](https://arxiv.org/pdf/2607.02578v1#page=2) ·
[Issue #37025](https://github.com/the-omega-institute/trureturing/issues/37025)

Write the binary pattern as
\[
p=x_1^{a_1}\cdots x_r^{a_r},\qquad
a_i\ge1,\quad x_{i+1}=1-x_i,\quad
r\ge2,\quad \ell=\sum_{i=1}^r a_i.
\]
An occurrence in a word \(w\) is a strictly increasing tuple of \(\ell\)
positions spelling \(p\). Let \(c_p(w)\) count these tuples, and put
\(B_p(n,k)=|\{w\in\{0,1\}^n:c_p(w)=k\}|\).
For every integer \(k\ge1\), \(B_p(n,k)\) is eventually a polynomial
of degree at most \(D=\ell-r+1\). Assign degree \(-\infty\) to the zero
eventual polynomial.

**Classification.** The eventual degree equals \(D\) if and only if one
of the following cases holds.

1. Some \(a_i=1\). Every positive \(k\) qualifies.
2. All \(a_i\ge2\) and \(r=2\). With \(a=a_1,b=a_2\), the criterion
   is attainability of \(k\), equivalently the existence of integers
   \(b\le m\le b+k-1\) and
   \(a\le u_1\le\cdots\le u_{m-b+1}\le a+k-1\) satisfying
   \[
   k=\sum_{j=1}^{m-b+1}\binom{m-j}{b-1}\binom{u_j}{a}.
   \tag{1}
   \]
   The equivalence with attainability also holds if either run has
   length one.
3. All \(a_i\ge2\) and \(r\ge3\). The criterion is
   \[
   k=\binom A{a_1}\binom B{a_r}
   \tag{2}
   \]
   for integers \(a_1\le A\le a_1+k-1\) and
   \(a_r\le B\le a_r+k-1\).

## Motivation

The frozen module `D5/S1/Words/Complexity/ExactDecks/Growth/ExactDeckCore`
identifies `scatteredCount pattern source` with the multiplicity of
`pattern` in `source.sublistsLen pattern.length` through
`scatteredCount_eq_count_sublistsLen`. This is the same convention of
counting all position selections used in Bruda's Definitions 1.1–1.2.
The problem concerns how the number of source words in a fixed
multiplicity class grows with source length.
[Existing formal count](../D5/S1/Words/Complexity/ExactDecks/Growth/ExactDeckCore.lean) ·
[Canonical source note](../Library/Automata/bruda2026enumerating.md)

## Gap

Theorem 1.4 proves the upper bound and two sufficient conditions
(singleton run or a boundary run of length \(b\ge2\) with
\(k=\binom{b+s}{b}\) for some \(s\ge0\)). Section 4.2 records
Valentino Vito's counterexample \(p=0011,k=5\) to necessity of those
two conditions.

Scott Schubr previously gave the full binary classification in
Theorem 1.1 of *Maximal Degree in Binary Subsequence-Frequency
Enumeration*, dated 30 November 2026. The theorem also gives the
coefficient of \(n^D\) for two runs and for at least three runs with
no interior singleton. Multiplying that coefficient by \(D!\)
counts the representing weighted Ferrers diagrams or ordered pairs
of boundary lengths, respectively.
[Schubr, Theorem 1.1](https://doi.org/10.5281/zenodo.24692520)

Schubr's *Maximal Degree in Subsequence-Frequency Enumeration over
Finite Alphabets*, also dated 30 November 2026, gives the
finite-alphabet classification in Theorem 8.1 for the polynomial
multiplying \((m-1)^n\), where \(m\) is the alphabet size.
Lemma 8.3 gives its leading coefficient when the count is attainable.
[Schubr, Theorem 8.1 and Lemma 8.3](https://doi.org/10.5281/zenodo.24698208)

## Route

The proof below reproduces the binary degree classification. In the
two-run case it expresses attainability by the bounded binomial sum
(1), corresponding to Schubr's weighted Ferrers criterion.

### 1. Exact enumeration using a finite automaton

Fix \(p,k\), set \(C=k+1\), and track \(q_0=1\) and \(q_i\) for
\(1\le i\le\ell\), the numbers of occurrences of the prefixes of
length \(i\) in the text read so far, capped at \(C\). On reading a
letter \(z\), update simultaneously from the old coordinates by
\[
q_i'=\min(C,q_i+\mathbf{1}_{z=p_i}q_{i-1}).
\tag{3}
\]
An occurrence either omits the new position or uses it as its last
position. This proves the uncapped recurrence. Capping commutes with
the addition of nonnegative counts because
\(\min(C,\min(C,v)+\min(C,w))=\min(C,v+w)\).
The initial state is \((1,0,\ldots,0)\), and a state is accepting
exactly when \(q_\ell=k\).

Coordinates never decrease. Every edge changing the state increases
\(\sum_{i=1}^\ell q_i\), so such edges form a finite directed acyclic
graph whose paths have length at most \(\ell C\). Retain only states
reachable from the initial state that have a continuation to
acceptance. Each of these states has at most one self-loop letter.
Indeed, if both letters fixed the state, every continuation would fix
it. Appending \(C\) copies of \(p\) gives at least \(C\)
occurrences, precluding acceptance.

Erase the self-loops of an accepting walk and retain its strict
labeled path \(P\). The endpoint may be any accepting state, including
one encountered earlier on a different accepting path. Let \(d(P)\)
be the number of strict edges and \(h(P)\) the number of loop vertices
on the path, including both endpoints when they have loops. The
initial state loops on \(1-p_1\), so \(h(P)\ge1\). Each choice of
nonnegative repetition counts for these unique loop letters gives
one word. The deterministic walk of that word recovers the path and
all repetition counts. Hence for \(n\ge\ell C\),
\[
B_p(n,k)=\sum_P
\binom{n-d(P)+h(P)-1}{h(P)-1}.
\tag{4}
\]
The sum has finitely many paths. Every summand has positive leading
coefficient and degree \(h(P)-1\). Therefore if any word realizes
\(k\), the eventual degree is \(\max_P h(P)-1\). If there is no
accepting path, \(B_p(n,k)=0\) for all \(n\).

### 2. Safe cuts and joint insertions

For a realizing word \(w\), a cut separates its first \(t\) positions
from the rest, where \(0\le t\le |w|\). Let \(g\) be the largest
length of a prefix of \(p\) that embeds on the left, and \(u\) the
largest length of a suffix that embeds on the right. Splitting any
full occurrence at the cut gives \(g+u\ge\ell\).

An inserted letter \(z\) can be used at pattern position \(i\)
exactly if \(p_i=z\) and
\[
i\in I(g,u)=[\ell-u,g+1]\cap[1,\ell].
\tag{5}
\]
The prefix of length \(i-1\) and suffix of length \(\ell-i\)
must embed on the two sides. Conversely such embeddings concatenate
with the inserted position. Call a letter safe at the cut if its bit
is absent from \(I(g,u)\), which is nonempty. The binary alphabet
gives at most one safe bit. If a safe bit exists, the interval
belongs to a single run of \(p\).

Greedy forward matching takes the earliest available next required
letter and therefore achieves the largest prefix length, by induction
on the matched positions. Reverse greedy matching achieves the largest
suffix length by the same argument reading backwards. If \(g<\ell\),
then \(g+1\in I(g,u)\), so the safe bit leaves the forward greedy
state unchanged. If \(u<\ell\), then \(\ell-u\in I(g,u)\), so it
also leaves the reverse greedy state unchanged. Completed states
remain complete.

Choose any set of safe cuts and insert arbitrary repetitions of
their safe bits, simultaneously. The forward greedy scan, by induction
over the original cuts from left to right, has its original value
throughout each inserted block. The reverse scan has its original
value throughout each such block by reverse induction. Thus before
and after any particular inserted position the applicable values
in (5) are the original \(g,u\) of its cut. No full occurrence can
use any inserted position. All original occurrences persist, giving
exactly \(k\) occurrences in every joint expansion.

Suppose there are \(d\ge1\) such cuts, with any two cuts inserting
the same bit separated by an original letter of the opposite bit.
Use inserted lengths \(H+s_i\) with \(H>|w|\) and \(s_i\ge0\).
Every inserted block then belongs to a different maximal run. The
runs of length at least \(H\) are precisely the runs containing these
blocks. The adjoining original letters of each such run depend only
on the cuts and their bits, because all the inserted blocks are
positive. Subtracting their fixed lengths and \(H\) from each long
run in order recovers all \(s_i\). In particular for
\(n\ge |w|+dH\) this yields at least
\[
\binom{n-|w|-dH+d-1}{d-1}
\tag{6}
\]
distinct length-\(n\) words of count \(k\).

### 3. Upper bound and saturation of individual runs

Read the strict labels of an accepting path as a representative word
\(w\). At a vertex with a self-loop, insertion of the loop bit at
the associated cut preserves the final capped state and hence the
exact count \(k\). All old occurrences persist, so the loop bit
is safe by (5). Associate that cut with the unique pattern run
containing \(I(g,u)\).

For an interior run occupying indices \(a+1,\ldots,a+L\), the
permitted forward values are \(a+1\le g\le a+L-1\). For \(g=0\)
the interval contains index 1, and for \(g=\ell\) it contains
index \(\ell\). For \(0<g<\ell\) the interval contains both
\(g\) and \(g+1\) since \(g+u\ge\ell\), proving the claimed
range. For the first run the permitted values are
\(0\le g\le a_1-1\). For the last run the reverse argument
gives \(0\le u\le a_r-1\).

Two loop cuts with \(g<\ell\) cannot have the same \(g\).
Otherwise the intervening letters all differ from \(p_{g+1}\)
since the forward greedy state does not advance. The first letter
after the earlier cut is then its unique safe bit, hence its loop bit,
which contradicts the strictness of its outgoing edge. Likewise,
two loop cuts with the same \(u<\ell\) would have no
\(p_{\ell-u}\) between them by the reverse greedy scan. The first
letter after the earlier cut would again be its loop bit, contradicting
strictness. This second argument applies to the last run.

The loop-count bounds are consequently \(a_1\) and \(a_r\)
at the boundaries and \(a_i-1\) for each interior run. In total,
\[
h(P)\le a_1+a_r+\sum_{i=2}^{r-1}(a_i-1)=\ell-r+2.
\tag{7}
\]
Equation (4) proves the eventual degree bound. Equality in degree
holds exactly when some accepting path saturates (7), which requires
each individual run to attain its bound.

### 4. Necessity of the boundary product

Suppose \(r\ge3\), all \(a_i\ge2\), and an accepting path
saturates (7). For each interior pattern run \(b^L\), occupying
indices \(a+1,\ldots,a+L\), its \(L-1\) loop cuts have all the
permitted forward values. In particular there is a cut \(t\) with
\(g=a+1\).

In the representative word, let \(E\) be the earliest end of an
embedding of \(p_1\cdots p_a\) and \(S\) the latest start of an
embedding of \(p_{a+L+1}\cdots p_\ell\). These prefixes and suffixes
are nonempty, and every full occurrence places the \(L\) letters
of the run strictly between \(E\) and \(S\).

There is exactly one letter \(b\) in \((E,t]\). There is at least
one because the prefix of length \(a+1\) embeds by \(t\).
Two such letters could be appended to a prefix ending at \(E\),
contradicting \(g=a+1\). Also \(t<S\) since in any full occurrence
the letter at pattern index \(a+2\) lies after \(t\), and the suffix
following the run begins still later.

If \((t,S)\) contained \(L\) copies of \(b\), these copies followed
by a suffix starting at \(S\) would embed the pattern from index
\(a+1\) onward to the right of the cut. The safe bit at the cut
is \(1-b=p_a\). An embedding on the left of the prefix of length
\(a-1\), the inserted bit at index \(a\), and the described suffix
would then form a full occurrence using the inserted position.
This contradicts safety. Thus \((t,S)\) has at most \(L-1\)
copies of \(b\). There are exactly \(L\) copies in \((E,S)\)
because every full occurrence needs \(L\) there. All occurrences
use exactly these same positions.

Applying the argument to every interior run supplies the fixed
ordered tuple \(J\) of all interior positions, whose order is witnessed
by any full occurrence. Let \(A\) count positions of bit \(x_1\)
before the first member of \(J\) and \(B\) count positions of bit
\(x_r\) after its last member. Each occurrence gives an
\(a_1\)-subset of the first positions and an \(a_r\)-subset of the
last positions. Conversely each such ordered pair concatenates in
order with \(J\) to give exactly one occurrence. The two sets
are disjoint even when \(r=3\) and the endpoint bits agree. This
proves (2). Both factors are positive and at most \(k\).
For \(v\ge b\ge1\), fixing \(b-1\) selected positions gives
\(\binom vb\ge v-b+1\). The claimed finite bounds on \(A,B\)
follow.

The forced-position argument requires a saturated path and an
interior run of length at least two. When \(L=1\), the interior
bound is zero and imposes no such restriction.

### 5. Sufficiency for a singleton or a boundary product

Consider a host word with exactly \(r\) runs, with the same ordered
bits as the pattern and lengths \(N_i\ge a_i\). A selected position
belonging to pattern run \(i\) has witnessed \(i-1\) changes of
bit up to that position and \(r-i\) changes after it. If the host
run containing it has index \(j\), these facts require
\(j-1\ge i-1\) and \(r-j\ge r-i\). Hence \(j=i\). Every
occurrence therefore chooses exactly \(a_i\) positions in host
run \(i\), and every such choice concatenates to an occurrence.
The count is \(\prod_i\binom{N_i}{a_i}\).

For the singleton case set \(N_i=k\) for one singleton run and
\(N_j=a_j\) for every other run. For the boundary-product case
set \(N_1=A,N_r=B\) and \(N_i=a_i\) for all interior runs.
In both cases the host has exactly \(k\) occurrences, and every
nonsingleton interior run has nominal length.

Mark the following cuts, inserting the bit opposite that of the
associated run.

- At the first run, take the start and the cuts just after its
  first \(s\) letters for \(1\le s<a_1\). Here \(g=s\)
  (including \(g=0\) at the start), and (5) lies in the first run.
- At the last run, take the end and the cuts just before its
  last \(s\) letters for \(1\le s<a_r\). Here \(u=s\)
  (including \(u=0\) at the end), so (5) lies in the last run.
- At an interior run of length \(L\ge2\) at pattern indices
  \(a+1,\ldots,a+L\), take the cuts after its first \(s\)
  letters for \(1\le s<L\). The prefix of length \(a+s\)
  embeds on the left. The prefix of length \(a+s+1\) has the
  same number of runs as the left host but requires more than its
  \(s\) final matching letters, which the run alignment argument
  rules out. Hence \(g=a+s\). On the right, the suffix starting
  at \(a+1\) requires \(L\) letters in the first host run,
  whose length on that side is \(L-s\). Consequently
  \(u\le\ell-a-1\). Equation (5) lies entirely in the interior
  run, proving safety. A singleton interior run needs no cuts.

The marked cuts are distinct. Within a group an original matching
letter separates any two cuts, and the earlier of two different
groups inserting the same bit has at least one matching letter
following its last cut before the later group. The cuts satisfy
the separation hypothesis of (6). Their total is
\(d=a_1+a_r+\sum_{i=2}^{r-1}(a_i-1)=\ell-r+2\).
The lower bound (6) has degree \(d-1=D\). Together with (4)
and (7), this proves the desired equality for both constructions.

### 6. Two runs and the bounded arithmetic test

Let \(p=x^a y^b\), \(x\ne y\), and suppose \(c_p(w)=k>0\).
Mark the start and the cuts after the first \(s\) copies of \(x\)
for \(1\le s<a\), using \(y\) as the safe bit. The forward
values are \(0,\ldots,a-1\), and (5) lies in the first run.
Mark the end and the cuts before the last \(s\) copies of \(y\)
for \(1\le s<b\), using \(x\) as the safe bit. The reverse
values are \(0,\ldots,b-1\), and (5) lies in the last run.
The \(a\)-th \(x\) from the left precedes the \(b\)-th \(y\)
from the right because a full occurrence exists. The groups of cuts
are disjoint. Within either group an original opposite bit separates
the cuts, and the groups insert different bits. Now (6) gives degree
at least \(a+b-1=D\), while (7) gives the upper bound. Conversely,
degree \(D\) requires a realizing word by (4).

To test attainability, discard the \(y\)-positions before the
\(a\)-th \(x\), which cannot be used in an occurrence. Let
\(m\) be the number of remaining \(y\)-positions and \(u_j\)
the number of \(x\)-positions before the \(j\)-th remaining
\(y\). An occurrence whose first selected \(y\) has index
\(j\) selects \(a\) positions from its \(u_j\) predecessors
of bit \(x\) and \(b-1\) positions from the \(m-j\) later
copies of \(y\). Summing yields (1).
The first \(a\) copies of \(x\) precede all \(m\) remaining
\(y\)'s, so \(\binom mb\le k\). For each
\(j\le m-b+1\), the weight \(\binom{m-j}{b-1}\) in (1)
is at least one and hence \(\binom{u_j}{a}\le k\).
The inequality \(\binom vd\ge v-d+1\) gives all stated
finite ranges.

Conversely extend a qualifying nondecreasing sequence through
\(j=m\) by repeating its last value. Start with \(x^{u_1}y\)
and append \(x^{u_j-u_{j-1}}y\) for \(j=2,\ldots,m\).
Exactly \(u_j\) copies of \(x\) precede the \(j\)-th \(y\),
so its count is (1). This establishes the two-run case for all
positive \(a,b,k\). For \(0011,k=5\), take \(m=3\),
\((u_1,u_2)=(2,3)\), giving the witness \(001011\) and
eventual degree three. This completes the classification.

## Falsifier

For a binary pattern with \(r\ge2\) and a positive \(k\), evaluate
whether the applicable case of the classification holds. Independently
test whether the exact maximum number of loop vertices on an accepting
strict path is \(\ell-r+2\). If there is no accepting path, the loop
test is false and the degree is \(-\infty\). A disagreement between
these two Boolean results refutes the classification. The recurrence
below computes the loop test exactly.

## Evidence

The registered finite event for #37025 concerns \(p=001100\) and
\(1\le k\le12\). Here \(D=4\), and (2) gives degree four
exactly at the products of two triangular numbers in that range.
The available positive factors are \(1,3,6,10\), so the products
at most twelve are \(1,3,6,9,10\).
[Registered event](https://github.com/the-omega-institute/trureturing/issues/37025#issuecomment-7298200354)

The finite calculation uses (3)–(4) with cap 13, which preserves exact
acceptance at all twelve targets. Enumerate reachable states from the initial
state by both transitions, omitting the constant coordinate \(q_0\)
from the stored tuple. There are 990 reachable states, 556 with last
coordinate below 13, and 501 among the latter that can reach at least
one positive target.

For each target \(k\), process the 556 states in decreasing coordinate
sum. Let \(H_k(q)\) be undefined if there is no continuation to
acceptance. Otherwise put
\[
H_k(q)=\mathbf 1_{\text{a loop at }q}
 +\max\bigl(\{0:q_\ell=k\}
     \cup\{H_k(q'):q\to q',\ q'\ne q,\ H_k(q')\text{ defined}\}\bigr).
\tag{8}
\]
In the absence of any candidates in the maximum, leave \(H_k(q)\)
undefined. Every strict successor has greater coordinate sum, so
(8) is a finite recursion. Induction in that order gives the maximum
loop count of accepting strict paths from each reachable state.
The table's productive-state count is the number of states with
defined \(H_k(q)\). Its maximum loop count is \(H_k(q^{\rm init})\).
Both columns come directly from (8). The degree is
\(H_k(q^{\rm init})-1\) when defined and \(-\infty\) otherwise.

| \(k\) | Product (2)? | Productive states | Maximum loop count | Eventual degree |
|---:|:---:|---:|---:|---:|
| 1 | yes | 101 | 5 | 4 |
| 2 | no | 0 | undefined | \(-\infty\) |
| 3 | yes | 186 | 5 | 4 |
| 4 | no | 0 | undefined | \(-\infty\) |
| 5 | no | 26 | 4 | 3 |
| 6 | yes | 173 | 5 | 4 |
| 7 | no | 13 | 4 | 3 |
| 8 | no | 23 | 4 | 3 |
| 9 | yes | 101 | 5 | 4 |
| 10 | yes | 179 | 5 | 4 |
| 11 | no | 0 | undefined | \(-\infty\) |
| 12 | no | 56 | 4 | 3 |

The maximum loop count is five exactly at the five products in the
registered range, confirming the event. The issue's finite calculation
uses the same capped-automaton method and gives the same three
aggregate state counts and all twelve eventual degrees.
[Finite evidence on issue #37025](https://github.com/the-omega-institute/trureturing/issues/37025#issuecomment-7298349669)

Bruda's skeleton bounds also give the fixed-position property.
In an interior run's window, all hatted letters representing long
runs lie between matching letters by Lemmas 2.8–2.9. The proof of
Lemma 2.8 bounds their number by \(\max(2a_i-\Lambda_i-1,0)\),
where \(\Lambda_i\) counts matching letters between the earliest
preceding prefix and latest following suffix. If the number of hats
reaches \(a_i-1>0\), the bound forces \(\Lambda_i=a_i\), since an
occurrence requires at least \(a_i\) matching letters there.
[Bruda v1, Lemmas 2.8–2.9, pp. 6–7](https://arxiv.org/pdf/2607.02578v1#page=6)

## Triage

The prose reproduction proves eventual polynomiality and the
degree-saturation equivalence for every binary pattern with \(r\ge2\)
and every integer \(k\ge1\), including the finite arithmetic test (1).
[Proof on issue #37025](https://github.com/the-omega-institute/trureturing/issues/37025#issuecomment-7298581813)

## ASSUMED-UNVERIFIED

The reported standalone Lean prototype checks remain unverified from
the cited sources, which lack pinned declarations and compile results.
The combined Lean theorem for the full classification, its bridge to
the repository's count interface, and its axiom closure remain open.
