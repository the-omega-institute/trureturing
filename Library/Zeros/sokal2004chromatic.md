---
bibkey: sokal2004chromatic
authors: Alan D. Sokal
year: 2004
title: Chromatic Roots are Dense in the Whole Complex Plane
doi: 10.1017/S0963548303006023
url: https://arxiv.org/abs/cond-mat/0012369v3
claim: Theorem 1.5 characterizes the limits of zeros of analytic exponential sums by their dominant bases and amplitudes.
strata_touched: []
license: citation-only
triage: anchor
---

# Limiting domination roots of square flowers

Let $F_{4,n}$, for $n\ge 1$, be the graph formed by identifying one vertex of each of $n$ copies of $C_4$. Write $D_n(z)=D(F_{4,n};z)$ and $`Z_n=\{z\in\mathbb C:D_n(z)=0\}`$. Jahari and Alikhani state Conjecture 2 as follows. [Original preprint, §2, p. 7](https://arxiv.org/pdf/1501.05856v1#page=7)

> The limit of domination roots of $F_{4,n}$ is hyperbola.

**The exact finite limit set is $`H\cup\{0\}`$, where**

```math
H=\{x+iy\in\mathbb C:(x+3/2)^2-y^2=1/4\}.
```

This holds both for the authors’ Definition 1, which includes every eventually persistent root, and for limits of roots along strictly increasing indices. Zero is persistent and isolated, so the assertion that the full limit set is a hyperbola is false under the paper’s definition. The assertion holds for the accumulation set of distinct root locations, and also for limits of nonzero roots along strictly increasing indices. Both sets are the entire hyperbola $H$. [Definition 1, §3.1, p. 11](https://arxiv.org/pdf/1501.05856v1#page=11)

## The graph formula

Label the hub $h$ and write cycle $i$ in order as $h,a_i,b_i,c_i,h$. For ordinary domination a vertex must be selected or have a selected neighbor. A subset is uniquely determined by hub membership and its restrictions to the disjoint triples $`\{a_i,b_i,c_i\}`$. Cardinalities add over those choices. [Graph and domination definitions, pp. 1–3](https://arxiv.org/pdf/1501.05856v1#page=1)

- With $h$ selected, $a_i,c_i$ are dominated. Dominating $b_i$ requires a nonempty subset of its triple, with weight $X=3z+3z^2+z^3$ per petal. The hub contributes an additional $z$.
- With $h$ omitted, the choices that dominate $a_i-b_i-c_i$ are $`\{b_i\}`$, all three pairs, and the whole triple, with weight $Y=z+3z^2+z^3$. The hub is dominated exactly when some petal choice contains an endpoint. Subtract the sole forbidden product choice, $`\{b_i:1\le i\le n\}`$, of weight $z^n$.

Put $A(z)=z^2+3z+3$ and $B(z)=A(z)-2$. The count yields

```math
D_n(z)=zX^n+Y^n-z^n=z^n f_n(z),\qquad f_n(z)=zA(z)^n+B(z)^n-1.
```

This is the formula used in the square-friendship note in #37406. It also follows from Kotek, Preen, Simon, Tittmann and Trinks’s articulation formula. The single-square vector of Definition 4.1 is $(Y-z,z,X)^T$. Gluing at $h$ multiplies the selected-hub weights and supplies one $z$. For the omitted hub it multiplies the sums of the first two entries and subtracts the product of the undominated entries. [Related public note, #37406](https://github.com/the-omega-institute/trureturing/pull/37406/files) · [Kotek et al., Definition 4.1 and Theorem 4.2, p. 12](https://arxiv.org/pdf/1206.5926v2#page=12)

For comparison with the original Theorem 4, set $C=(1+z)^3+z$. The formula gives $D_1=z^2(z^2+4z+6)$ and, for $n\ge2$,

```math
D_n-CD_{n-1}=-(z^2+z)X^{n-1}-(1+3z)Y^{n-1}+(1+z)^3z^{n-1},
```

because $X-C=-(z+1)$, $Y-C=-(1+3z)$, and $C-z=(1+z)^3$. Finally $A(0)=3$, $B(0)=1$, and $f_n(0)=0$. Thus $`Z_n=\{z:f_n(z)=0\}`$ even at zero. Each $f_n$ is monic of degree $2n+1$. [Jahari–Alikhani, Theorem 4, p. 4](https://arxiv.org/pdf/1501.05856v1#page=4)

## Dominant bases

Apply the Beraha–Kahane–Weiss theorem to $f_n$, with amplitudes $(z,1,-1)$ and bases $(A,B,1)$. These are fixed, nonzero polynomials. The degrees separate the constant from the two quadratics. Since the quadratics are monic, proportionality would require equality, which their constant coefficients $3$ and $1$ exclude. This verifies the hypothesis of the source’s Theorem 9 and the no-degenerate-dominance hypothesis of Sokal’s analytic form on the connected open domain $\mathbb C$. The index $n=0$ in Sokal’s statement can be filled with $f_0=z$ and has no effect on the limits. [Theorem 9, p. 12](https://arxiv.org/pdf/1501.05856v1#page=12) · [Sokal, Theorem 1.5, pp. 7–8](https://arxiv.org/pdf/cond-mat/0012369v3#page=7)

For $w=A(z)=u+iv$ with $u,v\in\mathbb R$,

```math
|A(z)|^2-|B(z)|^2=|w|^2-|w-2|^2=4(u-1).
```

If $u>1$, then $|A|\ge u>1$ and $|A|>|B|$, so $A$ is uniquely dominant. If $u<1$, then $|B|\ge2-u>1$ and $|B|>|A|$, so $B$ is uniquely dominant. If $u=1$, the two moduli equal $\sqrt{1+v^2}\ge1$. They tie for the maximum, with the constant base joining the tie exactly at $v=0$. The points of three-way dominance are $-1$ and $-2$, the solutions of $A(z)=1$. Theorem 9(i) allows any group of at least two maximizing indices and requires strict inequality only against indices outside that group. The original proof of Theorem 10 explicitly lists the three-way tie. [Theorems 9 and 10, pp. 12–13](https://arxiv.org/pdf/1501.05856v1#page=12)

The only vanishing amplitude at a uniquely dominant base occurs at $z=0$, where $A$ is uniquely dominant and has amplitude $z$. Also,

```math
\operatorname{Re}A(x+iy)=(x+3/2)^2-y^2+3/4.
```

Hence the maximal ties give all of $H$. Theorem 9 yields $`H\cup\{0\}`$ with Definition 1. Sokal’s Theorem 1.5 yields $`\liminf Z_n=\limsup Z_n=H\cup\{0\}`$ as well. The lower limit means that every neighborhood meets $Z_n$ for all sufficiently large $n$. The upper limit means that every neighborhood meets $Z_n$ for infinitely many $n$. Membership in the upper limit is equivalent to convergence of some $z_k\in Z_{n_k}$ with strictly increasing $n_k$. In one direction use the neighborhoods of a convergent sequence. In the other choose roots in disks of radius $1/k$ successively at indices larger than the previous one. [Sokal, equations (1.5)–(1.8)](https://arxiv.org/pdf/cond-mat/0012369v3#page=7)

## Distinct locations and nonzero roots

On $|z|\le1/4$, the estimate $|A-3|\le13/16$ gives $|A|\ge35/16$ and $|B|\le29/16$. In particular $A$ has no zeros on a neighborhood of the closed disk. There the quotient is holomorphic and on the disk it satisfies

```math
\frac{f_n(z)}{A(z)^n}=z+E_n(z),\qquad
E_n(z)=(B(z)/A(z))^n-(1/A(z))^n,\qquad
|E_n(z)|\le (29/35)^n+(16/35)^n.
```

For $n\ge8$ the bound is strictly less than $1/4$, since $4(29^8+16^8)<35^8$. Rouché’s theorem on the circle $|z|=1/4$ gives one interior zero counted with multiplicity. The known root at zero fills the count, and the strict inequality excludes boundary zeros. Each of the first seven polynomials has finitely many zeros, so shrinking the disk to exclude their nonzero zeros leaves a disk containing only zero from $\bigcup_{n\ge1} Z_n$. Also $f_n'(0)=3^n+3n$, which gives multiplicity $n+1$ in $D_n$ for every $n\ge1$.

For $p\in H$, every disk about $p$ contains infinitely many other points of $H$ by the parametrizations $-3/2\pm\sqrt{1/4+t^2}+it$ for real $t$. In the disk of radius $1/k$ about $p$, choose one of those points and a smaller open disk about it disjoint from $p$, zero, and the finitely many previously chosen root locations. The lower-limit property gives a root in the smaller disk for all sufficiently large indices. Choose an index larger than all previous ones. This constructs a sequence of distinct nonzero root locations converging to $p$. Conversely, any accumulation point of $\bigcup_n Z_n$ has infinitely many distinct root locations in each punctured neighborhood. Each finite set of indices contributes only finitely many roots, so choosing in shrinking punctured disks while discarding the indices up to the previous choice yields a strictly increasing sequence of indices. Its limit lies in $`H\cup\{0\}`$ and the disk estimate excludes zero. The same estimate excludes zero as the limit of any sequence of nonzero roots with indices tending to infinity. This proves both versions of the hyperbola-only assertion.

The right branch also proves the claim about real parts made after Conjecture 2. Given $M>0$, take a point of $H$ with real part greater than $M$ and an open disk about it contained in $`\{\operatorname{Re}z>M\}`$. The lower-limit property puts a root in the disk for every sufficiently large $n$. Taking $M=k$ and choosing the indices successively gives a sequence of actual roots with real parts tending to $+\infty$. The original paper credits Brown and Tufts with an earlier right-half-plane example. [Original observation, p. 7](https://arxiv.org/pdf/1501.05856v1#page=7) · [Brown–Tufts](https://doi.org/10.1007/s00373-013-1306-z)

## Prior work and scope

- **Limit theorem.** S. Beraha, J. Kahane and N. J. Weiss announced the indexed zero-limit theorem in 1975 and gave the polynomial result in *Limits of zeros of recursively defined families of polynomials* (1978), pp. 213–232. Jahari and Alikhani cite Brown and Hickman’s restatement. Alan D. Sokal’s analytic formulation gives both zero-set limits and permits any number of maximizing indices. See *Chromatic Roots are Dense in the Whole Complex Plane*, *Combin. Probab. Comput.* **13** (2004), 221–261, Theorem 1.5. [BKW (1975)](https://doi.org/10.1073/pnas.72.11.4209) · [Brown–Hickman (2002)](https://doi.org/10.1016/S0012-365X(00)00402-7) · [Sokal, version 3](https://arxiv.org/abs/cond-mat/0012369v3) · [Sokal, journal DOI](https://doi.org/10.1017/S0963548303006023)
- **Related exact curves.** For triangle friendship graphs $K_1+nK_2$, Alikhani, Brown and Jahari’s §2 proof gives the tie curve $(\operatorname{Re}z+1)^2-(\operatorname{Im}z)^2=1/2$ and dominant-amplitude zero at $0$. The displayed Theorem 4 in arXiv v2 has conflicting signs and lists $-1$ as its extra point. For common-edge square books, Jahari and Alikhani give the limit curve and isolated points in Theorem 10 of the original preprint and treat generalized books in their 2016 journal article. Rather’s Theorem 5.1 also gives a limit set for common-edge books. The triangle, book, and square-flower families have $2n+1$, $2n+2$, and $3n+1$ vertices, respectively. [Triangle proof, pp. 6–7](https://arxiv.org/pdf/1401.2092v2#page=6) · [Book Theorem 10](https://arxiv.org/pdf/1501.05856v1#page=12) · [Generalized books (2016)](https://www.ijmex.com/index.php/ijmex/article/download/419/283) · [Rather, arXiv v2, §5](https://arxiv.org/pdf/2604.08998v2)
- **2026 author summary.** Ali Zeydi Abdian and Saeid Alikhani, *On the domination roots of friendship graphs and book graphs*, *J. Iran. Math. Soc.* **7** (2026), no. 1, 43–51, identify their friendship family as $K_1+nK_2$ and describe their limiting-curve result for books formed from copies of $C_4$ sharing an edge. The publisher returned HTTP 403. Any square-flower coverage in the full text remains unverified. [zbMATH author summary](https://zbmath.org/8238316) · [Journal DOI](https://doi.org/10.30504/jims.2026.572620.1318)
- **Square flowers.** Jahari and Alikhani give the graph recurrence and pose the conjecture. The closed formula is a specialization of the prior articulation theorem and is already used in #37406. MathDB #329735 indexes Conjecture 2 and lists no posted solution on the inspected page. The inspected mathematical texts and summaries yielded no earlier exact square-flower locus. Literature priority remains undetermined. [Original preprint](https://arxiv.org/abs/1501.05856v1) · [Public graph formula](https://github.com/the-omega-institute/trureturing/pull/37406/files) · [MathDB #329735](https://mathdb.com/p/329735)

The existing Mathlib scratch declarations `FriendRoots.squareFriendship_polynomial` and `FriendRoots.squareFriendship_eval` verify the identity for the ordinary graph enumerator. The application of the limit theorem, the topology of the zero sets, and the local Rouché argument are classical proofs. [Public graph enumeration and Lean scope](https://github.com/the-omega-institute/trureturing/pull/37406/files)
