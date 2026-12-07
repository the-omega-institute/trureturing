---
bibkey: zhangdong2026welsh
authors: Meiqiao Zhang and Fengming Dong
year: 2026
title: A sharp form of Welsh’s log-concavity inequality for chromatic polynomials
doi: 10.48550/arXiv.2611.32465
url: https://arxiv.org/abs/2611.32465v1
claim: "Theorem 1 proves the chromatic-polynomial midpoint inequality for finite simple graphs of order n at least one and every real x at least n - 1. Problem 6 asks for further graph classes beyond chordal graphs with the inequality at every real x at least the clique number."
strata_touched: []
license: citation-only
triage: anchor
---

# Zhang and Dong on Welsh’s chromatic-polynomial inequality

## Locator

Meiqiao Zhang and Fengming Dong, *A sharp form of Welsh’s log-concavity inequality for chromatic polynomials*, arXiv:2611.32465v1. Theorem 1, p. 3, proves

$$
P_G(x)^2\ge P_G(x-1)P_G(x+1)
$$

for every finite simple graph of order $n\ge1$ and every real $x\ge n-1$. Equality holds exactly for $G\cong K_n$, $n\ge2$, at $x=n-1$. Section 5 uses a perfect elimination ordering to obtain the clique-number threshold for chordal graphs. Problem 6, p. 11, asks for further classes with the inequality at every real $x\ge\omega(G)$. Problem 7 separately asks for a classification on a range of integer palettes. [arXiv record](https://arxiv.org/abs/2611.32465v1) · [arXiv DOI](https://doi.org/10.48550/arXiv.2611.32465) [Problem 6](https://arxiv.org/html/2611.32465v1#Thmtheorem6)

## Written solution to Problem 6

**Theorem A.** Start with a vertex and glue on complete graphs $K_m$ along cliques $K_s$ with $1\le s<m$, or odd cycles of length at least five along a vertex or an edge. Each shared clique is the exact intersection, all other vertices of the attached piece are fresh, and the union has only the edges of its two pieces. If $\omega(G)\ge3$, then the inequality is strict for every real $x\ge\omega(G)$.

**Theorem B.** Start with an odd cycle of length at least five and glue on further odd cycles of length at least five along vertices or edges with the same intersection rule. The graph has $\omega(G)=2$. The inequality holds for all real $x\ge2$ exactly when the cycle rank $c=|E(G)|-|V(G)|+1$ is odd. In the odd case equality occurs only at $x=2$. In the even case it fails throughout an interval immediately to the right of $2$.

The gluing identity divides the product of the chromatic polynomials by the chromatic polynomial of the shared clique. The normalized odd-cycle factors satisfy a strict midpoint inequality for $x>3$. The sign of $P_G(x-1)$ on $2<x<3$ is $(-1)^c$ in Theorem B. For even $c$, $P_G(1+\varepsilon)$ has order $c-e$ in $\varepsilon$, where $e$ counts edge attachments, while $P_G(2+\varepsilon)^2$ has order $2c$. This difference proves failure near $2$. The full proof also treats the endpoints and constructs arbitrarily large 2-connected nonchordal examples by attaching pentagons to a triangle. Two pentagons sharing an edge have $\Delta_G(5/2)=-420075/2048$. [Full proof and examples](../../Problems/zhang-dong-2026-chromatic-log-concavity.md)

Zhang and Dong are the problem authors. GPT Pro proposed the class theorems and obstruction, and Codex checked the argument and prepared the trureturing exposition. The argument uses the standard clique-gluing and cycle polynomials. Its scope is the real clique threshold for the specified graphs and the exact parity criterion within the cycle-gluing class. [Public proof](https://github.com/the-omega-institute/trureturing/issues/37279#issuecomment-7304360287) [Written mathematical disposition](https://github.com/the-omega-institute/trureturing/issues/37279#issuecomment-7304360717)

## Prior work and scope

- **Welsh, Brenti and Seymour.** Welsh and Francesco Brenti independently conjectured the inequality for integer evaluations. Paul Seymour disproved the general integer assertion with 3-chromatic examples at $k=6$, also giving earlier obstructions to a universal clique-number bound. The eight-vertex theta graph gives a different obstruction, at a noninteger argument, within the odd-cycle gluing class. The attribution and Seymour's construction are given by Zhang–Dong, §1 and §5, and Fadnavis, Theorems 1.1–1.2. [Brenti (1992), bibliographic record](https://api.crossref.org/works/10.1090/S0002-9947-1992-1069745-7) [Seymour (1997)](https://doi.org/10.1006/jctb.1997.1749) [Fadnavis, pp. 1–2](https://arxiv.org/pdf/1104.0707v4#page=2)
- **Dong, Koh and Teo (2005).** Zhang and Dong attribute the earlier order-threshold conjecture for real $x\ge n$ and a sufficient bound for connected graphs to this book. [Dong–Koh–Teo, bibliographic record](https://books.google.com/books?vid=ISBN9789812563170) [Zhang–Dong, §1](https://arxiv.org/html/2611.32465v1#S1)
- **Sukhada Fadnavis (2012).** Theorem 1.3 states a sufficient inequality for integer palette sizes $q\ge C\Delta+1$, where $\Delta$ is maximum degree and $C=\sqrt{2}K^*$ with $K^*<7$. The proof multiplies positive real-polynomial factors in the degree-dependent range. The stated bound depends on maximum degree, which can grow with the number of pieces even at fixed clique number. [Versioned preprint, Theorem 1.3 and §2](https://arxiv.org/pdf/1104.0707v4) [Journal DOI](https://doi.org/10.1016/j.ejc.2012.05.001)
- **Alan D. Sokal (2004).** Proposition 2.3 already gives a formula for the generalized theta graph, with one path per length and edge variable $v$. Taking $v=-1$ and lengths $1,4,4$ gives $x^{-1}(x-1)((x-1)^4-1)^2$ for the witness, the same polynomial as in the proof. The proposition supplies the polynomial used in the midpoint calculation. [Sokal, Proposition 2.3, equation (2.34)](https://arxiv.org/pdf/cond-mat/0012369v3#page=16)
- **Related chromatic-polynomial questions.** The title of S. G. Hoggar’s 1974 paper is a bibliographic lead. Dong, Ge, Gong, Ning, Ouyang and Tay’s Conjectures 2–3 concern higher derivatives of the logarithm of the signed chromatic polynomial at negative arguments. Peng, Little, Teo and Wang study chromatic equivalence of generalized polygon trees. [Hoggar (1974)](https://doi.org/10.1016/0095-8956(74)90071-9) [Dong et al., Conjectures 2–3](https://arxiv.org/pdf/1803.08658v3#page=17) [Peng, Little, Teo and Wang (1997), bibliographic record](https://api.crossref.org/works/10.1016/S0012-365X%2896%2900273-7)

Historical priority remains unverified. The accessible mathematical sources contain the order and degree bounds, the chordal case, a general obstruction, and the witness polynomial, with no identified earlier proof of either complete class theorem. Brenti, Seymour, Dong–Koh–Teo, Hoggar and the generalized-polygon-tree papers remain full-text limits on that statement.
