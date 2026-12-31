# Zero orders and point values of the golden Euler germ

## Abstract

Every meromorphic continuation of the golden Euler germ has positive finite order at the same off-line point. Changing isolated values hides the zero.

Let phi be the golden ratio, a = 1/phi^2, b = 1/(2 phi^3) and l = 1/(2 phi^2). Write H(t) for Re(s) > t, U for H(0) and B for the open band b < Re(s) < a. The open disk D has radius 1/10^8 and center 23815329946211908/10^17 + i 5256712292901926/10^15.

Set beta(v) = floor((v+1)phi) - 1 - v(1-phi). The sum of p^(-s beta(v)) over integers v starting at zero is L(p,s). Write G(s) for the product of L(p,s) over primes and P(s) for the product over natural p starting at zero with factor L(p,s) at primes and 1 elsewhere.

Mer and NF on U mean meromorphy and meromorphy in normal form. At a point, NF denotes local normal form, Cont continuity and An complex analyticity. Ord is the meromorphic order, with infinity for the zero germ. Limit(Z,z,0) means that Z tends to zero as s tends to z with s distinct from z.

**Theorem 1.1 (A common zero of the punctured germs).**

$$\begin{aligned}\exists z\in D, \operatorname{L}(2,z)=0 \land b<\operatorname{Re}(z) \land l<\operatorname{Re}(z) \land \operatorname{Re}(z)<a \land \operatorname{Re}(z)\neq l \land \operatorname{Im}(z)\neq 0 \land \\\forall Z:\mathbb{C}\to \mathbb{C}, \operatorname{Mer}(Z,U) \implies \\((\forall s\in \operatorname{H}(a), \operatorname{Z}(s)=\operatorname{G}(s)) \lor (\forall s\in \operatorname{H}(a), \operatorname{Z}(s)=\operatorname{P}(s))) \implies \\0<\operatorname{Ord}(Z,z) \land \operatorname{Ord}(Z,z)\neq \infty \land \operatorname{Limit}(Z,z,0) \land \\(\operatorname{Cont}(Z,z) \implies \operatorname{Z}(z)=0) \land (\operatorname{NF}(Z,z) \implies \operatorname{An}(Z,z) \land \operatorname{Z}(z)=0) \land \\\neg(\forall w\in B, 0<\operatorname{Ord}(Z,w) \implies \operatorname{Re}(w)=l) \land \\(\operatorname{Cont}(Z,z) \implies \neg(\forall w\in B, \operatorname{Cont}(Z,w) \land \operatorname{Z}(w)=0 \implies \operatorname{Re}(w)=l)) \land \\(\operatorname{NF}(Z,z) \implies \neg(\forall w\in B, \operatorname{An}(Z,w) \land \operatorname{Z}(w)=0 \implies \operatorname{Re}(w)=l))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/EulerGerm/GoldenGermO5Dichotomy.golden_germ_meromorphic_offline_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The factor at two has a zero in D. Bounding both coordinates by the radius puts the real part between 1/5 and 1/3 and the imaginary part above zero. Since phi squared equals phi plus one and 8/5 < phi < 2, this point lies strictly between l and a.

Inserting unit factors gives G = P. The product is analytic on H(a), so normalization there leaves it unchanged. The nonreal zero criterion makes the normalized function analytic and zero at z. Its punctured limit carries over to Z, giving positive order. The order at 1/phi^3 is minus one, so connectedness excludes infinite order anywhere in U.

Continuity at z forces the value to equal the limit. Normal form and positive order imply analyticity there. In each implication the same z contradicts localization to the line Re(s) = l.

**Theorem 1.2 (Changing all off-line zero values in the band).**

$$\begin{aligned}\exists Z:\mathbb{C}\to \mathbb{C}, \operatorname{Mer}(Z,U) \land \\(\forall s\in \operatorname{H}(a), \operatorname{Z}(s)=\operatorname{G}(s) \land \operatorname{Z}(s)=\operatorname{P}(s)) \land \\(\forall w\in B, \operatorname{Z}(w)=0 \implies \operatorname{Re}(w)=l) \land \\\exists N:\mathbb{C}\to \mathbb{C}, \operatorname{NF}(N,U) \land (\forall s\in \operatorname{H}(a), \operatorname{N}(s)=\operatorname{G}(s)) \land \\(\forall w\in U, \operatorname{Ord}(N,w)\neq \infty \land \operatorname{Isolated}(N,w) \land \\\operatorname{Same}(Z,N,w) \land \operatorname{Ord}(Z,w)=\operatorname{Ord}(N,w)) \land \\(\forall w\in \mathbb{C}, \operatorname{Z}(w)=\operatorname{Patch}(N,w)) \land \\(\forall w\in B, \operatorname{Re}(w)\neq l \implies \operatorname{N}(w)=0 \implies \\\operatorname{Z}(w)=1 \land \operatorname{Ord}(Z,w)\neq \infty \land \operatorname{Ord}(Z,w)\neq 0 \land \\(0<\operatorname{Ord}(Z,w) \iff \operatorname{An}(N,w)) \land \neg \operatorname{Cont}(Z,w) \land \neg \operatorname{An}(Z,w)) \land \\\exists z\in D, \operatorname{L}(2,z)=0 \land b<\operatorname{Re}(z) \land l<\operatorname{Re}(z) \land \operatorname{Re}(z)<a \land \operatorname{Im}(z)\neq 0 \land \\\operatorname{N}(z)=0 \land \operatorname{Z}(z)=1 \land 0<\operatorname{Ord}(Z,z) \land \operatorname{Ord}(Z,z)\neq \infty \land \neg \operatorname{Cont}(Z,z) \land \neg \operatorname{An}(Z,z)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/EulerGerm/GoldenGermO5Dichotomy.golden_germ_bare_meromorphic_o5_evasion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take punctured neighborhoods of w. Isolated(N,w) means N is nonzero throughout some such neighborhood. Same(Z,N,w) means equality throughout some such neighborhood. Patch(N,w) is 1 if w belongs to B, Re(w) differs from l and N(w) = 0. In every other case it is N(w).

Choose the normal continuation N. Finite order isolates its zero values throughout U. Hence Z given by Patch has the same punctured germ at each point, preserving meromorphy and order. On H(a) no value changes. Inside B a zero value can remain only on the line.

Normal form assigns zero also at poles. Every changed point has nonzero order, positive precisely at analytic zeros of N. Continuity of Z there would give punctured limit 1 and order zero. At the common point in D the order is positive even though the new value is 1.

## References

- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenGermO5Dichotomy.golden_germ_bare_meromorphic_o5_evasion`
- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenGermO5Dichotomy.golden_germ_meromorphic_offline_zero`
- Dependency: [D5/S3/Analytic/EulerGerm/GoldenGermCriticalStripZeros](GoldenGermCriticalStripZeros.md)
- Dependency: [D5/S3/Analytic/GermWindow/GermZeroCertificate](../GermWindow/GermZeroCertificate.md)
