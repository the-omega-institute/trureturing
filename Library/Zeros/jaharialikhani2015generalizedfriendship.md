---
bibkey: jaharialikhani2015generalizedfriendship
authors: Somayeh Jahari and Saeid Alikhani
year: 2015
title: Domination polynomial of generalized friendship and generalized book graphs
doi: 10.48550/arXiv.1501.05856
url: https://arxiv.org/abs/1501.05856v1
claim: "Section 2 Conjecture 1 asks about nonzero real domination roots for odd numbers of common-vertex square petals. Question 2 asks for a modulus bound for the same graphs."
strata_touched:
  - D5/S3/Combinatorics/Graph/Domination/RatherBookRootRefutation
license: citation-only
triage: anchor
---

# Domination roots of friendship graphs formed from squares

## Verified locator

Somayeh Jahari and Saeid Alikhani, *Domination polynomial of generalized friendship and generalized book graphs*, arXiv:1501.05856v1 (2015). The DOI identifies the arXiv preprint. [Version record](https://arxiv.org/abs/1501.05856v1) · [DOI](https://doi.org/10.48550/arXiv.1501.05856)

- Section 1, pp. 1–2 defines ordinary domination and its polynomial. [Definition](https://arxiv.org/pdf/1501.05856v1#page=1)
- Section 2, pp. 2–3 defines the common-vertex cycle family and illustrates the squares in Figure 2. [Family definition](https://arxiv.org/pdf/1501.05856v1#page=2) · [Figure 2](https://arxiv.org/pdf/1501.05856v1#page=3)
- Theorem 4, p. 4 states the recurrence for $n\ge2$ with the one-square base case. [Recurrence](https://arxiv.org/pdf/1501.05856v1#page=4)
- Conjecture 1 and Question 2 on p. 6 concern odd-petal real roots and the root-modulus bound, respectively. Conjecture 2 on p. 7 concerns the limiting locus. [Conjecture 1 and Question 2](https://arxiv.org/pdf/1501.05856v1#page=6) · [Conjecture 2](https://arxiv.org/pdf/1501.05856v1#page=7)

The authors’ related journal article, *Domination Polynomial of Generalized Book Graphs*, appeared in the *Journal of Mathematical Extension* 10(3) (2016), 35–45. The square-flower questions cited here are located in the preprint. [Journal article](https://www.ijmex.com/index.php/ijmex/article/view/419)

## Source and scope

For each $n\ge1$, let $F_{4,n}$ consist of the cycles $h,a_i,b_i,c_i,h$ for $1\le i\le n$, with common vertex $h$ and all other vertices distinct. Under ordinary domination, a subset $S$ dominates when every vertex belongs to $S$ or has a neighbor in $S$. Write $D_n(x)=\sum_{S\text{ dominates }F_{4,n}}x^{|S|}$ and $R_n=\max\{|z|:D_n(z)=0,\ z\in\mathbb C\}$.

Somayeh Jahari and Saeid Alikhani define the family in Section 2, pp. 2–3. Their Theorem 4 gives its recurrence, and printed p. 6 poses these two questions separately.

> **Conjecture 1** For every odd natural number $n$, no nonzero real number is a domination root of $F_{4,n}$.
>
> **Question 2** What is a good upper bound on the modulus of the roots of $F_{4,n}$?

Conjecture 1 holds. For Question 2 there is a bound for every $n\ge1$ and the sharp leading asymptotic $R_n\sim2\sqrt{n/\log n}$. The limiting-hyperbola conjecture on p. 7 concerns the finite limit set of the family’s roots and is a separate question. [Original arXiv v1, pp. 1–7](https://arxiv.org/pdf/1501.05856v1#page=6)

## Counting the dominating sets

If $h\in S$, then $h$ dominates $a_i,c_i$, and $b_i$ is dominated exactly when $S$ meets $\{a_i,b_i,c_i\}$. Each petal contributes $X=x^3+3x^2+3x$, and $h$ contributes $x$. If $h\notin S$, then the local subsets that dominate $a_i-b_i-c_i$ are $\{b_i\}$, all three pairs and the full triple. Their weight is $Y=x^3+3x^2+x$. The hub is dominated exactly when at least one local subset contains $a_i$ or $c_i$. The single excluded product choice consists of every $b_i$ and has weight $x^n$. The hub bit and the local restrictions recover $S$ uniquely, and the cardinalities add.

Put $A(x)=x^2+3x+3$ and $B(x)=A(x)-2=x^2+3x+1$. Then
$$
D_n(x)=xX^n+Y^n-x^n=x^n Q_n(x),\qquad
Q_n(x)=xA(x)^n+B(x)^n-1. \tag{1}
$$
The known enumeration machinery gives the same formula. In Kotek, Preen, Simon, Tittmann and Trinks’s Definition 4.1 and Theorem 4.2, the one-square articulation vector at $h$ is $(Y-x,x,X)^T$. The three entries record an omitted and dominated hub, an omitted and undominated hub, and a selected hub with its weight suppressed. Under their gluing matrix the selected entries multiply and contribute one factor $x$. For the omitted case the sum of the first two states multiplies, and the all-undominated product is subtracted. This gives (1). [Kotek et al., Section 4, printed p. 12](https://arxiv.org/pdf/1206.5926v2#page=12)

For a check against Jahari and Alikhani’s recurrence, put $C=(1+x)^3+x$. Its right side is $CD_{n-1}-(1+3x)Y^{n-1}+(1+x)^3x^{n-1}-(x^2+x)X^{n-1}$. Substitution of (1) reduces it to $xX^n+Y^n-x^n$ using $xC-(x^2+x)=xX$, $C-(1+3x)=Y$, and $(1+x)^3-C=-x$. The base case is $D_1=x^2(x^2+4x+6)$. We use (1) as an input to the root proofs, with no discovery claim for the formula. [Jahari–Alikhani, Theorem 4, pp. 4–6](https://arxiv.org/pdf/1501.05856v1#page=4)

The polynomial is monic of degree $3n+1$. Since $Q_n(0)=0$ and $Q_n'(0)=3^n+3n$, zero has multiplicity $n+1$. The remaining factor $P_n=Q_n/x$ is monic of degree $2n$ with constant term $3^n+3n$. Its roots are all nonzero.

## Conjecture 1

Assume $n$ is odd. For $x>0$ the full vertex set gives a positive term and all other terms are nonnegative. For $x<0$, $A(x)=(x+3/2)^2+3/4>0$. If $-3\le x<0$, then $B(x)=1+x(x+3)\le1$. The odd power is increasing on all of $\mathbb R$, so $Q_n(x)\le xA(x)^n<0$. If $x<-3$, then $1<B(x)<A(x)$ and $x<-1$, so
$$
Q_n(x)<-A(x)^n+B(x)^n-1<0.
$$
Thus $D_n(x)>0$ for every real $x\ne0$, because $x^n<0$ when $x<0$. With the factor at zero this proves $D_n(x)=0\iff x=0$.

## Question 2 and the finite bounds

All real logarithms below are natural. Let $z\ne0$ be a zero, with $r=|z|$. If $A(z)=0$, (1) would imply $(-2)^n=1$, impossible for $n\ge1$. Dividing $Q_n(z)=0$ by $A(z)^n$ gives
$$
z+(1-2/A(z))^n-A(z)^{-n}=0,\qquad
r\le e^{2n/|A(z)|}+|A(z)|^{-n}. \tag{2}
$$
The inequality uses $|1-2/A(z)|\le 1+2/|A(z)|\le e^{2/|A(z)|}$. The two roots of $A$ are $(-3\pm i\sqrt3)/2$, each of modulus $\sqrt3$. Hence $|A(z)|\ge(r-\sqrt3)^2$ for $r\ge\sqrt3$. When $r\ge\sqrt3+1$, the last term of (2) is at most $1$, and
$$
(r-\sqrt3)^2\log(r-1)\le 2n. \tag{3}
$$

Let $W(t)$ be the positive real Lambert function, defined by $W(t)e^{W(t)}=t$ for $t>0$. Put $s=r-\sqrt3$ in (3). Then $s\ge1$, $r-1\ge s$ and $s^2\log s\le 2n$. Monotonicity of $v e^v$ for $v\ge0$, with $v=2\log s$, gives $s\le e^{W(4n)/2}=\sqrt{4n/W(4n)}$. For $r<\sqrt3+1$ this bound on $r$ holds since $e^{W(4n)/2}>1$. The elementary bound uses $\log(r-1)\ge\log 2$ in (3) for $r\ge3$, and $\sqrt3+\sqrt{2n/\log 2}>3$ when $n\ge1$. By Vieta’s formula, $R_n^{2n}\ge |P_n(0)|$. Thus
$$
(3^n+3n)^{1/(2n)}
\le R_n \le
\sqrt3+\min\left\{\sqrt{\frac{4n}{W(4n)}},\sqrt{\frac{2n}{\log 2}}\right\}
\qquad (n\ge1). \tag{4}
$$

For $L=\tfrac12\log(2n)$, let $v_n=W(4n)/2$. Then $v_n+\frac12\log v_n=L$. As $n\to\infty$, $v_n\to\infty$, and for $v_n\ge1$ this identity gives $L-\frac12\log L\le v_n\le L$. It follows that $v_n/L\to1$ and $v_n=L-\frac12\log L+o(1)$. The Lambert bound in (4) now gives $\limsup R_n/(2\sqrt{n/\log n})\le1$. With this normalization, the ratio is used for $n>1$.

## The matching zero

Set
$$
S_n=e^L/\sqrt L,\qquad u_n(w)=L-\tfrac12\log L-\tfrac{i\pi}{2}+w,\qquad
z_n(w)=i e^L/\sqrt{u_n(w)}.
$$
For every fixed $M>0$, and all sufficiently large $n$, $u_n(w)$ lies in the open right half-plane on a neighborhood of $|w|\le M$. Take the holomorphic square root there that is positive on the positive real axis. Thus $z_n$ is holomorphic and nonzero on this neighborhood, $z_n^2=-2n/u_n$, and $z_n/S_n=i\sqrt L/\sqrt{u_n}\to i$ uniformly on the disk because $u_n/L\to1$.

Write $z=z_n(w)$, $\delta=3/z+3/z^2$ and $t=-2/A(z)$. Uniformly on the disk, $|z|\asymp\sqrt{n/L}$ and $\delta=O_M(\sqrt{L/n})$. Hence $A(z)=z^2(1+\delta)$, with $|A(z)|\ge c_M n/L$ for some $c_M>0$. The same conclusions hold on an open neighborhood by first bounding on a larger disk. The identity $t=u_n/[n(1+\delta)]$ implies $|t|=O_M(L/n)$. For $|t|\le1/2$, use the logarithm defined by the Taylor series at $1$, so $|\log(1+t)-t|\le 2|t|^2$. Its exponential is $1+t$. With $u=u_n(w)$ we have
$$
nt-u=-u\delta/(1+\delta),\qquad
\sup_{|w|\le M}|n\log(1+t)-u|
=O_M\!\left(\frac{L^{3/2}}{\sqrt n}+\frac{L^2}{n}\right)=o(1). \tag{5}
$$

Let $H_n(w)$ be the left side of (2) divided by $S_n$, with $z=z_n(w)$. The exact identity $e^u/S_n=-i e^w$ and (5) give $(1+t)^n/S_n=(-i e^w)e^{n\log(1+t)-u}\to -i e^w$ uniformly. Indeed, if $E_n$ denotes the supremum in (5), the middle term’s absolute error is at most $e^M E_n e^{E_n}$. The last term is bounded by $(L/(c_M n))^n/S_n$. Together with the first term $z_n/S_n$, this proves locally uniform convergence to $H(w)=i(1-e^w)$, with $H_n$ holomorphic on a neighborhood of each fixed closed disk for all sufficiently large $n$.

On $|w|=1/4$, the exponential series gives $|H(w)|\ge 3/2-e^{1/4}>0$. Its zeros are $2\pi i k$ with $k\in\mathbb Z$, and the zero at $0$ is simple. Uniform convergence makes $|H_n-H|<|H|$ on this circle for every sufficiently large $n$. Rouché’s theorem gives exactly one zero $w_n$ in the disk, counted with multiplicity. Since both $z_n(w_n)$ and $A(z_n(w_n))$ are nonzero, (2) gives an actual zero of $D_n$. Its modulus satisfies
$$
|z_n(w_n)|=\sqrt{\frac{2n}{|u_n(w_n)|}}
\sim \sqrt{\frac{2n}{L}}\sim 2\sqrt{\frac{n}{\log n}}.
$$
This proves the matching lower limit along all positive integers tending to infinity. With (4), it gives $R_n\sim2\sqrt{n/\log n}$.

One can also read off the next term in the denominator. Uniform convergence on the closed disk implies $w_n\to0$, since every subsequential limit of $w_n$ is a zero of $H$ there. Thus $|u_n(w_n)|=L-\tfrac12\log L+o(1)$, using the bounded imaginary part and the real part tending to infinity. This bounds $2n/R_n^2$ from above. The Lambert bound gives the lower estimate
$$
\frac{2n}{R_n^2}\ge v_n(1+\sqrt{3v_n/(2n)})^{-2}
=v_n+O(v_n^{3/2}/\sqrt n)=v_n+o(1),
$$
so $2n/R_n^2=L-\tfrac12\log L+o(1)$.

## Small parameters

The six pairs, four triples and full set in a single $C_4$ give $D_1=x^2(x^2+4x+6)$, so $R_1=\sqrt6$. For $n=2$, (1) gives $D_2=x^3(x^4+7x^3+21x^2+29x+15)$. With $y=x+3/2$ its quartic factor is $y^2(y+1/2)^2+\frac{11}{4}(y-1/22)^2+\frac2{11}>0$ over $\mathbb R$. The odd theorem covers $n=3$, and (4) covers every positive parameter. The extension at $n=0$ retains the isolated hub and has polynomial $x$.

## Prior work and attribution

- **Conjecture 1.** The question is Jahari and Alikhani’s. The `Pro47` GPT Pro search proposed the petal count specialization and the all-odd sign argument. Alikhani, Brown and Jahari’s Theorem 2 proves the analogous result for the common-vertex *triangle* family $K_1+nK_2$, with polynomial $[x(x+2)]^n+x(1+x)^{2n}$. In their proof the division by $(1+x)^{2n}$ is valid away from $-1$, where the original polynomial directly gives $D(F_n,-1)=(-1)^n$. Jahari and Alikhani’s 2018 Theorem 3.1 also gives the result for triangles. MathDB #329734 indexes the exact square-flower conjecture and lists zero posted solutions. [Source question](https://arxiv.org/pdf/1501.05856v1#page=6) · [Triangle proof](https://arxiv.org/pdf/1401.2092v2) · [2018 paper](https://www.ejgta.org/index.php/ejgta/article/download/400/pdf_62) · [MathDB #329734](https://mathdb.com/p/329734)
- **Question 2.** The question is Jahari and Alikhani’s. The Codex coordination candidate in issue #37371 proposed the constant $2$, the scaled zero equation, and the Rouché approach. Rather’s Theorem 4.1 in both arXiv versions also uses a divided root equation, with $z=-[1-(1+z)^{-2}]^n$ for the triangle family away from $z=0,-1$. For $r>1$ it yields $(r-1)^2\log r\le n$ using $|1+z|\ge r-1$. Its upper-envelope leading constant is $\sqrt2$ on the $\sqrt{n/\log n}$ scale. This differs from (2), which has a $2/A(z)$ term and an additional $A(z)^{-n}$ term. Rather’s Theorem 3.1 concerns even triangle petals. His Section 5 concerns common-edge books, whose polynomial is $[x(x+2)]^n(2x+1)+x^2(1+x)^{2n}-2x^n$. The books have $2n+2$ vertices and share $C_4$ at $n=1$ with the square flowers of order $3n+1$. The posted MathDB #374122 solution by Shivam Patel and repository issue #23025 use this $n=1$ value to refute the all-$n$ book Conjecture 5.4. MathDB #329735 concerns the distinct limiting-hyperbola conjecture, and the recorded MathDB search returned no exact Question 2 entry. [Candidate](https://github.com/the-omega-institute/trureturing/issues/37371) · [Rather v1](https://arxiv.org/pdf/2604.08998v1) · [Rather v2](https://arxiv.org/pdf/2604.08998v2) · [Book counterexample](https://mathdb.com/p/374122) · [Repository issue #23025](https://github.com/the-omega-institute/trureturing/issues/23025) · [MathDB #329735](https://mathdb.com/p/329735)
- **Other families and general bounds.** Jahari and Alikhani’s generalized-book journal paper treats shared-path books. Rather’s JCMCC Theorem 2.10 counts the universal-hub clique-petal family $K_1+(nK_n)$. Estrada and Benzi cite the original preprint for flower terminology in their work on core-satellite spectra. The Li–Mu bibliographic record concerns independent domination. [Generalized books](https://www.ijmex.com/index.php/ijmex/article/download/419/283) · [Rather’s JCMCC paper](https://combinatorialpress.com/jcmcc-articles/volume-126/on-domination-polynomials-of-some-graphs/) · [Estrada–Benzi](https://arxiv.org/pdf/1510.07954) · [Li–Mu](https://doi.org/10.1016/j.dam.2026.03.019)
- **Summary-level evidence.** Zeydi Abdian and Alikhani’s indexed author summary gives the even triangle real-root classification and an eventual triangle modulus bound $1+\sqrt{2n/\log n}$, and reports a limiting curve and an asymptotic modulus bound for common-edge books. Oboudi’s indexed author summary states $|z+1|\le(2^N-1)^{1/(\delta+1)}$ for a graph of order $N$ and minimum degree $\delta$. For the square flowers this yields the coarser bound $R_n\le1+(2^{3n+1}-1)^{1/3}$. The journal full texts were inaccessible for both sources. [Zeydi Abdian–Alikhani summary](https://zbmath.org/8238316) · [Journal DOI](https://doi.org/10.30504/jims.2026.572620.1318) · [Oboudi summary](https://zbmath.org/1333.05229) · [Journal DOI](https://doi.org/10.1016/j.dam.2015.12.010)

The inspected sources contain neither a proof of the all-odd square-flower claim nor the sharp square-flower radius. This is a bounded literature finding per question. Global priority remains undetermined. Confidence is high in both proofs, with end-to-end scratch Lean evidence for Conjecture 1 and a checked analytic proof of the sharp conclusion for Question 2.

## Lean verification

An independent Mathlib scratch proof models the graph as `SimpleGraph (Option (Fin n × Fin 3))` and counts the actual subsets satisfying closed-neighborhood domination. Its `FriendRoots.squareFriendship_polynomial` and `FriendRoots.squareFriendship_eval` establish (1) for all natural $n$ over a commutative coefficient ring, including the isolated-hub extension. `FriendRoots.squareFriendship_dominationCount` proves the total count $7^n+5^n-1$. `FriendRoots.odd_real_root_iff_zero` proves Conjecture 1 end to end for all odd $n$. The independent proof review also checked the two local absent-hub truth tables, the factorizations for $n=1,2$, and odd real-root equivalence at the level of the closed expression.

For Question 2, `FriendRoots.complex_root_exp_bound` gives the norm inequality in (2) with $z\ne0$ and $A(z)\ne0$ as hypotheses. `FriendRoots.complex_root_log_bound` gives $(r^2-3r-3)\log(r-1)\le2n$ for roots of modulus $r\ge8$. The finite bound `FriendRoots.complex_root_modulus_bound` quantifies over all complex roots and all real $t>0$ and proves
$$
r\le \max\left\{8,\ 1+e^t,\ \frac{3+\sqrt{21+8n/t}}{2}\right\}.
$$
As a mathematical corollary, $t=\tfrac12\log n-\log\log n>0$ for large $n$ gives the same leading upper limit, since $e^t=\sqrt n/\log n$ and the quadratic term has leading size $2\sqrt{n/\log n}$. Estimate (3) applies from $r\ge\sqrt3+1$, a smaller threshold than $r\ge8$. The Lambert bound in (4) can exceed the parameterized Lean bound. For $n=10^6$, taking $t=6.332$ in the latter gives an upper bound of about $563.52$, whereas the Lambert bound is about $563.76$. The written argument establishes this parameter specialization, estimate (3), the explicit bounds (4), the Rouché step and both asymptotic conclusions. The scratch checks used Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The printed axiom closure is contained in `{Classical.choice, Quot.sound, propext}`. The square-flower declarations are scratch results outside the repository’s frozen registry.

## Problem dossiers

- [Conjecture 1](../../Problems/jahari-alikhani-2015-square-friendship-odd-real-roots.md)
- [Question 2](../../Problems/jahari-alikhani-2015-square-friendship-root-modulus.md)
