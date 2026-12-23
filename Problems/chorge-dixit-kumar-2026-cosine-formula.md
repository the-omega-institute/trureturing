---
slug: chorge-dixit-kumar-2026-cosine-formula
bibkey: chorgedixitkumar2026mittag
doi: null
url: https://arxiv.org/abs/2612.05967v1
triage: theorem
motivation_gids:
  - D5/S3/Analytic/Fourier/ChorgeCosineRefutation.result
  - D5/S3/Analytic/Fourier/ChorgeCosineRefutation.corrected
---

# The cosine-integral identity in Corollary 5.3

## Problem

Chorge, Dixit and Kumar ask in §10(1), p. 34:

> It would be nice to obtain a direct proof of Corollary 5.3. Also, it seems that the result is valid not just for \(w>0\) but for \(\operatorname{Re}(w)>0\) as well.

Corollary 5.3, p. 18, states (5.8) for integral \(k\geq0\) and real \(w>0\).
Write \(B(k,w)\) for its left-hand side, the limit at complex \(z=0\) of the
\(k\)-th complex derivative of the power cosine series. Write \(L(k,w)\)
for the logarithmic cosine series with the factor \((-2)^k\).
The printed assertion is \(B(k,w)=L(k,w)+A(k,w)\), where
\[
 A(k,w)=\frac{(-2)^{k-2}}{iw}
   \bigl(\log^k(-iw)-\log^k(iw)\bigr).
\]
The sum starts at frequency \(2\pi\). Each summand is an improper
integral over the positive real axis with weight \(\cos(2\pi mt)\)
for \(m\geq1\). The two power terms use \((t\pm iw)^{-2z-1}\).
The logarithmic terms use \(\log^k(t\pm iw)/(t\pm iw)\).
All powers and logarithms use the principal branch. [Equation (5.8)](https://arxiv.org/html/2612.05967v1#S5.E8) · [§10(1)](https://arxiv.org/html/2612.05967v1#S10.I1.i1.p1.1)

## Motivation

A direct limit argument determines which boundary terms survive
differentiation and identifies the complex domain of the resulting formula.

## Gap

The final addend in the printed statement is incompatible with the
actual derivative limit at \(k=1,w=1\). The scope of the literature
search and the antecedent used in the paper are recorded in the
[preregistration](https://github.com/the-omega-institute/trureturing/issues/39830).

## Route

For \(\operatorname{Re}w>0\), the paths \(t\pm iw\) have imaginary parts
\(\pm\operatorname{Re}w\) and avoid the branch cut. Two integrations by
parts express each shifted cosine integral as
\[
 -\frac{f'(0)+\int_0^\infty f''(t)\cos(2\pi mt)\,dt}{(2\pi m)^2},
\]
where \(f\) is the shifted power kernel at the relevant parameter
derivative order. On \(|z|<1/8\), an integrable bound for the second spatial
derivative at each parameter derivative order yields a summable bound
proportional to \(m^{-2}\). The bound justifies differentiation under the
integrals and through the series. Evaluation at zero gives \(B=L\).

At \(k=w=1\), the two logarithms are \(-i\pi/2\) and \(i\pi/2\).
Consequently the printed addend is
\( (-1/2)(-i\pi)/i=\pi/2\), and the printed left side minus the
printed right side is \(-\pi/2\).

## Falsifier

The single admissible point \(k=w=1\) refutes the printed universal
equality. The two sides have convergent improper-integral series
at the required arguments, and the derivative has an actual limit.

## Evidence

`D5/S3/Analytic/Fourier/ChorgeCosineRefutation.result` has type
`¬ claim`, where `claim` quantifies over natural \(k\) and positive
real \(w\) in the displayed orientation. The theorem `corrected`
establishes the punctured derivative limit, convergence of each truncated
power integral and summability of its values for \(|z|<1/8\), and
convergence of each truncated logarithmic integral and summability of
its values. The corrected theorem applies to every natural \(k\) and
complex \(w\) with positive real part. Both public theorems use
`Classical.choice`, `Quot.sound` and `propext`.

## Triage

- Proved. Deleting the final addend gives the corrected equality across
  the full right half-plane with the convergence clauses above.
- Refuted. The proposed extension with the printed addend already fails
  at a positive real parameter.
- Open here. Other domains for \(w\) and larger disks for \(z\) are
  outside the established scope.

## ASSUMED-UNVERIFIED

The journal version of the cited antecedent has not been checked.
The source-owner registration and compiled binding for `corrected`
remain open. [Reg #39849](https://github.com/the-omega-institute/trureturing/issues/39849)
