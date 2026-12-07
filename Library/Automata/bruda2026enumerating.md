---
bibkey: bruda2026enumerating
authors: Glenn Bruda
year: 2026
title: Enumerating binary words restricted by subsequence frequency
doi: 10.48550/arXiv.2607.02578
url: https://arxiv.org/pdf/2607.02578v1
claim: "Theorem 1.4 proves an eventual degree bound for binary words of fixed positive subsequence frequency. Section 4.2 asks for a complete characterization of equality, for every binary pattern with at least two runs and every positive count."
strata_touched:
  - D5/S1/Words/Complexity/ExactDecks/Growth/ExactDeckCore
license: citation-only
triage: anchor
---

# Enumerating binary words restricted by subsequence frequency

## Verified locator

DOI 10.48550/arXiv.2607.02578. The cited manuscript is
arXiv:2607.02578v1, dated 30 June 2026, with 21 PDF pages.
URL https://arxiv.org/pdf/2607.02578v1.
[Versioned abstract](https://arxiv.org/abs/2607.02578v1)

- Printed p. 2 (PDF page 2), Definitions 1.1–1.3 and Theorem 1.4,
  define occurrences by increasing position tuples, their count
  across binary words, and maximal constant runs. For a pattern
  of length \(\ell\) with \(r\ge2\) runs and \(k\ge1\),
  \(B_p(n,k)\) is eventually polynomial of degree at most
  \(\ell-r+1\). The theorem gives two sufficient conditions for
  equality, a singleton run or a boundary run of size \(b\ge2\)
  with \(k=\binom{b+s}{b}\) for some \(s\ge0\).
  [PDF p. 2](https://arxiv.org/pdf/2607.02578v1#page=2)
- Section 2 defines skeleton words and proves the bound by
  counting families with independently variable long runs
  (Definition 2.3, Lemmas 2.4–2.5 and 2.8–2.11, proof of
  Theorem 1.4). The run-window counting bounds distinguish the
  interior runs and the two boundaries.
  [Section 2 in the versioned manuscript](https://arxiv.org/pdf/2607.02578v1)
- Printed p. 19 (PDF page 19), §4.2, “Completely determining
  when deg(\(B_p(n,k)\)) = \(\ell-r+1\),” explicitly asks to
  completely determine the equality cases. Its final sentence is
  “Thus, since these two conditions are not exhaustive as we
  initially thought, we propose completely determining when
  \(\deg(B_p(n,k))=\ell-r+1\).” The paragraph credits Valentino
  Vito with the example \(k=5,p=0011\).
  [PDF p. 19](https://arxiv.org/pdf/2607.02578v1#page=19)

## Source scope and result

The paper's \(c_p(w)\) counts distinct increasing position
selections spelling the binary pattern, with multiplicity when
different positions spell identical words. Its \(B_p(n,k)\)
counts length-\(n\) binary words whose count equals \(k\).
The degree is that of the eventual polynomial in \(n\). The
classification uses the binary alphabet, positive \(k\), and
\(r\ge2\). The frozen declaration
`scatteredCount_eq_count_sublistsLen` in
`D5/S1/Words/Complexity/ExactDecks/Growth/ExactDeckCore`
provides the motivating formal count interface.

The dossier for issue #37025 reproduces the binary three-way
equivalence for attainment of degree \(\ell-r+1\) previously
published by Scott Schubr. A singleton pattern run permits
every positive count. For exactly two nonsingleton runs
\(x^a y^b\), equality holds precisely when the count is
attainable, with an explicit bounded binomial-sum test.
For at least three runs, all of lengths at least two, equality
holds precisely when
\[
k=\binom{a_1+s}{a_1}\binom{a_r+t}{a_r},
\qquad s,t\ge0\text{ integers}.
\]
Here \(a_1,a_r\) are the lengths of the boundary runs. In this third case, on an accepting path saturating the degree
bound, all interior positions are forced. The two boundary subsets vary independently.
The proof covers matching endpoint bits as well as opposite bits.

For the registered pattern \(001100\) and counts 1 through 12,
the degree-four cases are exactly \(1,3,6,9,10\). The degrees
for \(5,7,8,12\) are three, and \(2,4,11\) are unattainable.
The dossier computes the per-target productive-state and maximum
loop counts by its recurrence (8). The issue comment corroborates
the aggregate state counts and eventual degrees using the same
capped-automaton method.
[Finite evidence on issue #37025](https://github.com/the-omega-institute/trureturing/issues/37025#issuecomment-7298349669)

The dossier gives a complete prose proof. The reported standalone Lean
prototype checks remain unverified from the cited sources. The combined
Lean theorem, its bridge to the repository's count interface, and its
axiom closure remain open.
[Problem dossier](../../Problems/bruda-2026-subsequence-frequency-degree.md) ·
[Issue #37025](https://github.com/the-omega-institute/trureturing/issues/37025)

## Related work and boundaries

The cited source attributes the small-count results underlying
Theorem 1.4 to Menon and Singh, reference [13], Propositions
3.2, 3.4, 3.8 and 3.11, and the counterexample to Vito,
reference [19].

Scott Schubr gave the full binary classification in Theorem 1.1
of *Maximal Degree in Binary Subsequence-Frequency Enumeration*,
dated 30 November 2026. In the two-run case and the case of at
least three runs with no interior singleton, the theorem also
gives the coefficient of \(n^{\ell-r+1}\). Multiplying it by
\((\ell-r+1)!\) gives the number of representing weighted Ferrers
diagrams or ordered pairs of boundary lengths, respectively.
[Schubr, Theorem 1.1](https://doi.org/10.5281/zenodo.24692520)

Schubr's *Maximal Degree in Subsequence-Frequency Enumeration over
Finite Alphabets*, also dated 30 November 2026, gives the
corresponding classification in Theorem 8.1 for the polynomial
multiplying \((m-1)^n\), where \(m\) is the alphabet size.
Lemma 8.3 gives its leading coefficient when the count is attainable.
[Schubr, Theorem 8.1 and Lemma 8.3](https://doi.org/10.5281/zenodo.24698208)
