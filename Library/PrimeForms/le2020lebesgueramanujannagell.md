---
bibkey: le2020lebesgueramanujannagell
authors: Maohua Le and Gökhan Soydan
year: 2020
title: "A brief survey on the generalized Lebesgue-Ramanujan-Nagell equation"
doi: 10.48550/arXiv.2001.09617
url: https://arxiv.org/abs/2001.09617
claim: "Theorem 2.7 lists every D for which x^2 + D^m = 2^(n+2) has more than one solution in positive integers x, m, n, together with all solutions in those cases."
strata_touched:
  - D5/S3/Factorization/PowerTwoDifferenceSquare
license: citation-only
triage: anchor
---

<!-- GID: D5/L/PrimeForms/le2020lebesgueramanujannagell -->

# Solutions of x^2 + D^m = 2^(n+2) and differences of powers that are squares

## Verified locator

M. Le and G. Soydan, *A brief survey on the generalized
Lebesgue-Ramanujan-Nagell equation*, Surveys in Mathematics and its
Applications 15 (2020), 473-523; Section 2.3, equation (2.15) and Theorem 2.7.

- DOI: 10.48550/arXiv.2001.09617 (the arXiv version)
- URL: https://arxiv.org/abs/2001.09617

The independent reviewer of the module below read Section 2.3 in the full text
of arXiv version 1. The theorem is on pages 8 and 9 of that version. The
journal volume and pages come from the publisher's listing. The journal text was not
compared with the arXiv version.

## Statement used

Let N*(D, 2) be the number of solutions of x^2 + D^m = 2^(n+2) in positive
integers x, m, n. Theorem 2.7 says that N*(D, 2) is at most 1 except in these
cases, where it lists all solutions (x, m, n):

1. D = 7, with (1,1,1), (3,1,2), (5,1,3), (11,1,5), (181,1,13) and (13,3,7).
2. D = 23, with (3,1,3) and (45,1,9).
3. D = 2^(r+2) - 1 for an integer r at least 2, with (1,1,r) and
   (2^(r+1) - 1, 1, 2r).

The survey obtains this list by combining Bugeaud (Monatsh. Math. 132, 2001),
Bugeaud and Shorey (J. reine angew. Math. 539, 2001) and Le (Comment. Math.
Univ. St. Pauli 43, 1994) with the theorem of Bilu, Hanrot and Voutier. Those
three papers were not read for this note.

## Consequence for differences of powers

Suppose (2^d)^L - (2^d - 1)^L = x^2 with d at least 1 and L at least 2.

- For d at least 4, D = 2^d - 1 falls under case 3 with r = d - 2. Both
  solutions have m = 1, so none has m = L.
- For d = 3, the only solution in case 1 with m greater than 1 is
  13^2 + 7^3 = 2^9, so L = 3.
- For d = 2 and L odd, x^2 + 3^L is 4 modulo 8, while 4^L is 0 modulo 8. For L
  even the difference is 3 modulo 4.
- For d = 1 the difference 2^L - 1 is 3 modulo 4.

This gives the whole classification stated in
`D5/S3/Factorization/PowerTwoDifferenceSquare`. The deduction above is
elementary once Theorem 2.7 is granted. The Lean proof in that module does not
use Theorem 2.7.

## The case of odd exponents at least five

H. Darmon and L. Merel, *Winding quotients and some variants of Fermat's Last
Theorem*, J. reine angew. Math. 490 (1997), 81-100, Main Theorem part 2, states
that x^n + y^n = z^2 has no nontrivial primitive solution for n at least 4. With
x = 2^d and y = -(2^d - 1) it covers odd L at least 5. It does not cover L = 3.
The reviewer read the statement in the authors' text.
