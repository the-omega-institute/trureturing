---
bibkey: eliahou2023buchweitz
authors: Shalom Eliahou, Juan Ignacio García-García, Daniel Marín-Aragón, and Alberto Vigneron-Tenorio
year: 2023
title: The Buchweitz Set of a Numerical Semigroup
doi: 10.1007/s00574-022-00322-8
url: https://arxiv.org/abs/2011.09187v2
claim: "Questions 4.1 and 4.2 ask whether the Buchweitz set is an integer interval and whether the signed sumset excess is unimodal. Question 4.3 asks whether every finite subset of the integers at least two is a Buchweitz set. All three questions include numerical-semigroup gapsets."
strata_touched:
  - D5/S3/Arith/Additive/NathansonProblem15
  - D5/S3/Arith/Additive/NumericalSemigroupRealizability
license: citation-only
triage: anchor
---

# The Buchweitz set and signed sumset excess

## Verified locator

ArXiv:2011.09187v2 is dated 24 November 2020. Definition 1.1 and Notation
1.2 are on p. 2, the proof of Proposition 3.7 is on pp. 8–11, and §4,
Questions 4.1–4.3, is on p. 12. The journal version appeared online on
6 December 2022 in *Bulletin of the Brazilian
Mathematical Society, New Series* 54, article 4 (2023). The journal
retains the definition and question numbering.
[Versioned URL](https://arxiv.org/abs/2011.09187v2) ·
[Definitions](https://arxiv.org/pdf/2011.09187v2#page=2) ·
[§4](https://arxiv.org/pdf/2011.09187v2#page=12) ·
[DOI 10.1007/s00574-022-00322-8](https://doi.org/10.1007/s00574-022-00322-8)

## Statement and scope

For finite $A\subseteq\mathbb Z$, the set $nA$ comprises sums of exactly
$n$ elements of $A$, with repetitions allowed. Definition 1.1 uses
$\beta_A(n)=|nA|-(2n-1)(|A|-1)$ for $n\ge1$. The Buchweitz set
$\mathcal B(A)=\{n\ge2:\beta_A(n)>0\}$ starts at $2$. A gapset is the
complement of a cofinite additive submonoid of $\mathbb N_0$. In the
proof of Theorem 2.3, substituting the definition into the eventual
formula $|nA|=(f-1)n+b$ gives
$\beta_A(n)=(f-2g+1)n+b+g-1$ for $f=\max A$ and $g=|A|$.
The display uses $2n+1$ instead of $2n-1$, and the stated
nonpositivity at $f=2g-1$ also fails. For $A=\{1,2,6,7\}$, sums with
exactly $k$ summands from $\{6,7\}$ fill $[n+5k,2n+5k]$.
For $n\ge4$, these intervals for $0\le k\le n$ cover $[n,7n]$,
so $|nA|=6n+1$ and $\beta_A(n)=4$ despite $f=2g-1$. This also
refutes the finiteness claim at equality in Corollary 2.4. The
dossier determines its tail directly.
[Definition 1.1 and Notation 1.2](https://arxiv.org/pdf/2011.09187v2#page=2) ·
[Theorem 2.3](https://arxiv.org/pdf/2011.09187v2#page=4)

- **Question 4.1** asks whether $\mathcal B(A)$ is always an integer
  interval for finite $A\subseteq\mathbb Z$, and in particular for
  gapsets. [Original question](https://arxiv.org/pdf/2011.09187v2#page=12)
- **Question 4.2** asks whether the function $\beta_A(n)$ is unimodal
  for the same classes of $A$. [Original question](https://arxiv.org/pdf/2011.09187v2#page=12)
- **Question 4.3** asks whether every finite $T\subseteq\{2,3,\ldots\}$,
  including the empty set, equals $\mathcal B(A)$ for some finite
  $A\subseteq\mathbb N_0$. In the stronger form $A$ must be a gapset.
  The equality specifies membership at every $n\ge2$.
  [Original question](https://arxiv.org/pdf/2011.09187v2#page=12)

## Related work and search scope

The paper's own Proposition 3.7 answers Question 4.2 negatively. At
$k=1$ its formulas give $\beta_G(2)=-2$, $\beta_G(3)=-4$ and
$\beta_G(9)=2$, a strict valley. Its positive support is the interval
$[9,11]$. The published calculation in #36960 gives a gapset of
multiplicity $87$ with $\mathcal B(G)=\{2,6\}$ and
$(\beta_G(2),\beta_G(3),\beta_G(6))=(3,0,3)$, answering both questions
negatively even for gapsets.
[Proposition 3.7](https://arxiv.org/pdf/2011.09187v2#page=8) ·
[Signed excess formulas](https://arxiv.org/pdf/2011.09187v2#page=11) ·
[#36960 proof](https://github.com/the-omega-institute/trureturing/issues/36960#issuecomment-7297256522)

For Question 4.3, the paper realizes the empty target in Example 1.4
and families of intervals in Propositions 3.4–3.7. The proofs in #36960
realize the particular disconnected targets $\{2,6\}$ and $\{2,4\}$.
The problem dossier proves that every finite target is realized by
infinitely many depth-two numerical-semigroup gapsets. It gives the exact
sumset cardinality and signed excess at every order using an lcm.
The separate formal companion on draft #37052 uses a factorial in
place of the lcm and proves exact support with unbounded least
conductors. First-freeze admission remains on hold for its four
candidate modules. This literature note accompanies the proposed
written publication in #37248.
[Example 1.4](https://arxiv.org/pdf/2011.09187v2#page=2) ·
[Propositions 3.4–3.7](https://arxiv.org/pdf/2011.09187v2#page=6) ·
[$\{2,6\}$ proof](https://github.com/the-omega-institute/trureturing/issues/36960#issuecomment-7297256522) ·
[$\{2,4\}$ proof](https://github.com/the-omega-institute/trureturing/issues/36960#issuecomment-7297374786) ·
[Problem dossier](../../Problems/eliahou-et-al-buchweitz-universal-realization.md) ·
[#37248](https://github.com/the-omega-institute/trureturing/pull/37248) ·
[Lean companion at the checked revision](https://github.com/the-omega-institute/trureturing/blob/58caecdf6149249c01ff57023e82464ba24b33b8/D5/S3/Arith/NumericalSemigroups/Buchweitz/Realization.lean#L129) ·
[#37052](https://github.com/the-omega-institute/trureturing/pull/37052) ·
[#37034](https://github.com/the-omega-institute/trureturing/issues/37034)

Kravitz's Theorems 1.1–1.2 prescribe relative orders of iterated sumset
sizes for freely chosen sets. The integer result includes ties and a
prescribed order at every index past the chosen prefix. Péringuey and de
Roton's Theorem 1 gives alternating comparisons along a sequence of
orders for two integer sets of equal size and diameter. Fox, Kravitz and
Zhang's Theorem 1.2 prescribes exact differences $|nA|-|nB|$ through a
finite prefix. Question 4.3 requires control of one set against its own
threshold $(2n-1)(|A|-1)$ at every $n\ge2$. In the gapset case its
complement must also be closed under addition. Eliahou and Mazumdar's
Theorem 4.12 realizes cardinality profiles satisfying the Macaulay growth
bounds in an abelian semigroup chosen by the construction. The carrier
required by Question 4.3 is the nonnegative integers.
[Kravitz](https://arxiv.org/pdf/2412.18598v3) ·
[Péringuey and de Roton](https://arxiv.org/pdf/2505.11233v1#page=2) ·
[Fox, Kravitz and Zhang](https://arxiv.org/pdf/2506.05691v1#page=2) ·
[Eliahou and Mazumdar](https://arxiv.org/pdf/2310.10241v1#page=14)

The bounded search covered selected arXiv results on Buchweitz sets,
gapsets and iterated sumsets, later work of the authors, available
citing records, and searches on MathDB and MathOverflow. Some citing
records were available only as metadata. Independent access to the
MathDB and MathOverflow query endpoints remains unverified. Within
the sources inspected,
no earlier counterexample to Question 4.1 or earlier exact solution
to either form of Question 4.3 was identified. The checked source of the
Question 4.2 counterexample is Proposition 3.7 itself. Literature
priority remains unverified.
[ArXiv search](https://arxiv.org/search/?query=%22Buchweitz+set%22&searchtype=all) ·
[Semantic Scholar citations](https://api.semanticscholar.org/graph/v1/paper/ARXIV:2011.09187/citations?fields=title,year,externalIds&limit=50) ·
[OpenAlex citations](https://api.openalex.org/works?filter=cites:W4311607197&per-page=25) ·
[MathDB search](https://mathdb.com/search?q=Buchweitz+set) ·
[MathOverflow search](https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=%22Buchweitz%20set%22)
