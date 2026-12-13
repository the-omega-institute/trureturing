---
slug: barry-2026-sprugnoli-a080100-row-sums
bibkey: barry2026sprugnolihalves
doi: 10.48550/arXiv.2612.09989
url: https://arxiv.org/pdf/2612.09989v1
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/Algebraic/BarryA080100.result
---

# Barry's A080100 conjecture for the Sprugnoli vertical half

## Problem

“Taking this array modulo 2, gives row sums that we conjecture are the
sequence A080100.” Barry specifies \(a_n=2^{z(n)}\), where \(z(n)\) counts
zeros in the binary expansion. [arXiv:2612.09989v1, §6, p. 12](https://arxiv.org/pdf/2612.09989v1#page=12)

For \(0\le k\le n\), take the vertical-half entry from the first
binomial product on p. 11.
\[
V_{n,k}=\binom{(2n-k)\bmod 2}{n\bmod 2}
        \binom{\lfloor(2n-k)/2\rfloor}{\lfloor n/2\rfloor}.
\]
With \(C(x)\) the Catalan series in \(\mathbb Z[[x]]\), the triple on
p. 12 specifies \(g=(1-4x^2)^{-1}\), \(f_1=x(1+xC(x^2))\), and
\(f_2=xC(x^2)\). The §2 entry convention gives
\[
T_{n,k}=[x^n]\,g f_1^{k\bmod 2}(xf_2)^{\lfloor k/2\rfloor}.
\]
The entries are integers. In either case take the least nonnegative
remainder modulo two of each entry and sum over \(k=0,\ldots,n\) in
\(\mathbb N\). Count binary digits without leading zeros and use
\(z(0)=0\), as specified by the initial term \(a_0=1\).
[Entry convention, p. 3](https://arxiv.org/pdf/2612.09989v1#page=3) ·
[Vertical-half formula, p. 11](https://arxiv.org/pdf/2612.09989v1#page=11) ·
[OEIS A080100](https://oeis.org/A080100/internal)

## Motivation

The formula counts the odd entries in a row by the binary digits of its
index. At \((2,0)\), the vertical-half formula yields \(2\), whereas the
coefficient formula yields \(4\). An entrywise congruence resolves the
row-sum question for both formulas.

## Gap

Barry identifies A080100 as the row sums after entrywise reduction
modulo two of the Rueppel Riordan triangle. OEIS A080100 gives the
binary recurrence and the earlier equivalent parity sums
\(\sum_{k=0}^{n}(\binom{n+k}{k}\bmod 2)\) (Benoit Cloitre, 2004)
and \(\sum_{k=0}^{n}(\binom{2n-k}{n}\bmod 2)\) (Paul Barry, 2004). The bounded literature search in #43824 found
these statements and left the correspondence between the two formulas
in the 2026 paper unresolved.
[Barry, arXiv:2005.04066v2, §9, p. 31](https://arxiv.org/pdf/2005.04066v2#page=31) ·
[OEIS A080100](https://oeis.org/A080100/internal) ·
[Preregistration #43824](https://github.com/the-omega-institute/trureturing/issues/43824)

## Route

In characteristic two set \(U=xC(x)\). Then \(U=x+U^2\) and
\(F(x)^2=F(x^2)\) for every series over \(\mathbb F_2\). The triple
reduces to \(g=1,\ f_1=U,\ xf_2=U^2\), so its column \(k\) is \(U^k\).

The even and odd coefficient sections of \(U^{2j}\) are \(U^j\) and
\(0\). Those of \(U^{2j+1}\) are \(U^{j+1}\) and \(U^j\). Lucas's
theorem gives these same four cases for the parity of
\(\binom{2n-k}{n}\). Induction on \(n\) identifies it with
\([x^n]U^k\) for every \(0\le k\le n\). One Lucas step at \((2n-k,n)\)
gives the parity of \(V_{n,k}\) as well.

Write \(S(n)\) for the shared sum of residues. The odd row \(2r+1\)
gets a copy of row \(r\) in its odd columns and zeros in its even columns.
For \(2r>0\), the even columns copy all of row \(r\), and the odd columns
copy row \(r\) with its zero first entry omitted. Thus \(S(0)=1\),
\(S(2r+1)=S(r)\), and \(S(2r)=2S(r)\) for \(r>0\). Appending a
binary digit gives the same recurrences for \(2^{z(n)}\).

## Falsifier

A row whose sum of least nonnegative residues differs from \(2^{z(n)}\)
would refute the corresponding row-sum identity. In-range entries with
different residues would refute the entrywise correspondence.

## Evidence

The theorem [result](../D5/S1/Recurrence/Algebraic/BarryA080100.lean)
gives both equalities for every natural row index. The row sums use
integer remainders converted to natural numbers. The exponent is the
number of zeros in the Mathlib list of base-two digits, which is empty
at zero.
[Blueprint](../Blueprint/D5/S1/Recurrence/Algebraic/BarryA080100.md) ·
[Literature note](../Library/RecurrenceAlgebraic/barry2026sprugnolihalves.md)

## Triage

Tier 1. Resolution claim `Proved` under `open-problem-resolution`.
Declared utility is none. [Issue #43824](https://github.com/the-omega-institute/trureturing/issues/43824)

## ASSUMED-UNVERIFIED

Global proof priority remains unverified beyond the bounded searches in
#43824. Citation API limits left parts of the citation record unchecked.
OEIS A080100 records the earlier parity sums credited above, and Barry's
2020 preprint identifies the Rueppel triangle row sums with A080100.
The frozen theorem establishes both Sprugnoli row-sum identities for every
natural row index with no unresolved mathematical premise.
[OEIS A080100](https://oeis.org/A080100/internal) ·
[Barry, arXiv:2005.04066v2, §9, p. 31](https://arxiv.org/pdf/2005.04066v2#page=31) ·
[Issue #43824](https://github.com/the-omega-institute/trureturing/issues/43824)
