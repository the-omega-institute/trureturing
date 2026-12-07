---
slug: delaby-2026-three-arm-permutation-groups
bibkey: delaby2026trialities
doi: 10.48550/arXiv.2607.19230
url: https://arxiv.org/abs/2607.19230v1
triage: theorem
motivation_gids:
  - D5/S3/FiniteGroups/Semilinear/WeightedFixedSets
---

# Delaby’s three-arm permutation groups

## Problem

Let $k\ge1$ be an integer and let $c=(c_1,\ldots,c_k)\in\mathbb F_3^k$ satisfy $c_j\ne c_{j+1}$ for $1\le j<k$. Attach three paths of length $k$ to a common centre $o$. On arm $a\in\mathbb F_3$, the edge entering depth $j$ has colour $c_j+a$. For each $i\in\mathbb F_3$, let $r_i$ interchange the endpoints of every edge of colour $i$ and fix all other vertices. The original question classifies $G(c)=\langle r_0,r_1,r_2\rangle$ for every such $k,c$ on $n=3k+1$ vertices, up to the colouring symmetries in its two exceptional examples. Conjecture 7.1 is a separate geometry-existence question for $n\ge10$. [Delaby, §3 and Conjecture 7.2, printed p. 24](https://arxiv.org/pdf/2607.19230v1#page=24)

**Theorem.** For every $k,c$ above, the vertex permutation group is

```math
G(c)=
\begin{cases}
S_{3k+1} & k\text{ odd},\\ \mathrm{PSL}_3(2)\cong\mathrm{PSL}_2(7) & k=2,\\ \mathrm{PSL}_3(3) & k=4,\quad c_1,c_2,c_3\text{ pairwise distinct and }c_4=c_2,\\ A_{3k+1} & \text{all other even }k.
\end{cases}
```

The projective groups are identified through their natural actions on projective points. The order-168 group acts here on the seven points of $\mathrm{PG}(2,2)$. Its name $\mathrm{PSL}_2(7)$ refers to the abstract isomorphism. If $k=0$ is allowed by extending the construction to the edgeless graph, its generated group is $A_1=S_1$.

## Motivation

The number of fixed points of a colour involution can be compared with the number of fixed lines of a projective semilinear involution. In the related frozen semilinear fixed-set result, a nonzero solution of $\sigma(x)=ax$ exists exactly when the relative norm of $a$ is one. The projective argument below also needs descent of the full vector space and the distinction between invariant lines and fixed vectors. [Weighted semilinear fixed sets](../Blueprint/D5/S3/FiniteGroups/Semilinear/WeightedFixedSets.md)

## Gap

The source gives the two exceptional groups on particular labelled trees. The conjecture requires exhausting all admissible words. At degree thirteen, for example, three other normalized words must be excluded. The projective semilinear case also needs separate treatment, as one such involution can have the required number of fixed points in degree ten.

## Route

### Colouring conventions and counts

Use the source labels $o=1$, $A_j=j+1$, $B_j=k+j+1$, $C_j=2k+j+1$. They correspond to arms $0,1,2$ at depth $j$. In the two exceptional examples, $r_0,r_1,r_2$ are the source’s $\rho_1,\rho_2,\rho_3$ and the first arms are $01$ and $0121$. Products act rightmost first. [Delaby, p. 24](https://arxiv.org/pdf/2607.19230v1#page=24)

Every colour permutation is $x\mapsto ux+b$ with $`u\in\{1,-1\}`$ and $b\in\mathbb F_3$. Relabelling colours by this map and sending arm $a$ to arm $ua$ takes the construction for $c$ to that for $uc+b$. Changing the designated first arm adds a constant to the word. Conversely, a tree isomorphism preserves the unique degree-three centre and every depth. For a global colour permutation, the first-edge colours determine the arm map once the image of the first arm is chosen. These operations therefore give exactly the orbits of proper words under global colour permutation.

There are $3\cdot 2^{k-1}$ proper words. For $k\ge2$ a global colour permutation is uniquely determined by specifying the images of the first two letters, so each orbit has six words and a unique representative beginning with $01$. For $k=2$, all six words belong to one orbit. For $k=4$, the four representatives are $0101,0102,0120,0121$. The exceptional orbit consists of exactly six of the twenty-four words and has the pattern given in the theorem.

### Primitivity and a full cycle

Each colour occurs once among the three edges entering any depth. Properness makes the edges of one colour disjoint, so each $r_i$ is a product of $k$ transpositions and fixes $k+1=(n+2)/3$ vertices. Following a path one edge at a time by its colour involutions shows that $G(c)$ is transitive.

Let $`t=\prod_{j=1}^k(A_j\,B_j\,C_j)`$ be the arm rotation. It has order three, fixes just $o$, and satisfies $t r_i t^{-1}=r_{i+1}$ with indices modulo three. Thus $H=\langle r_0,t\rangle=\langle G(c),t\rangle$. A nonempty $H$-block can be translated to contain $o$. It is then $t$-invariant because its translate by $t$ also contains $o$. If it contains a noncentral vertex, it contains the whole triple at that depth. For each colour there is at most one incoming edge and at most one outgoing edge of that colour across the triple, so $r_i$ fixes at least one of its vertices. The block therefore intersects its translate by each $r_i$ and is invariant under all of $G(c)$. Transitivity makes it the entire vertex set. This proves primitivity of $H$.

The product of all edge transpositions of a finite tree, each used once in any order, is a full cycle. In each prefix of the product the used edges form a forest and the permutation has one cycle per forest component, including singletons. The next edge joins different components, and multiplication by that transposition joins their cycles. This gives the claim by induction. In particular $r_0r_1r_2$ is a full cycle. With $w=r_0t$, the conjugation identity gives $w^3=r_0r_1r_2$, so $w$ itself is a full cycle. Since $3(2k+1)=2n+1$ and $w$ has order $n$,

```math
w=(w^3)^{2k+1}\in G(c),\qquad t=r_0w\in G(c).
```

Thus $H=G(c)$. We use the rotation and the full cycle within the original colour group.

### The full-cycle classification

The three star transpositions give $S_4$ for $k=1$. Henceforth assume $k\ge2$ and that $G(c)$ does not contain $A_n$. Jones’s Theorem 1.2(1) applies to this primitive action and the $n$-cycle $w$. Its fixed-point parameter is zero. Up to permutation isomorphism it gives the following alternatives. [Jones, Theorem 1.2(1), pp. 159–160](https://doi.org/10.1017/S000497271300049X)

- If $C_p\le G(c)\le\mathrm{AGL}_1(p)$ in prime degree $p$, a nonidentity affine map fixes at most one point. Here $r_0$ fixes $k+1$.
- The exceptional actions of $`\mathrm{PSL}_2(11)`$, $`M_{11}`$ and $`M_{23}`$ have degrees $11,11,23$, each congruent to $2$ modulo three.
- In the projective alternative $\mathrm{PGL}_d(q)\le G(c)\le\mathrm{P}\Gamma\mathrm{L}_d(q)$ in degree $s_d(q)=1+q+\cdots+q^{d-1}$ for $d\ge2$. We use the action on lines of $\mathbb F_q^d$, or the dual description for hyperplanes.

In the projective case the field-component homomorphism has cyclic image and kernel $\mathrm{PGL}_d(q)$ in the ambient group. The image of $r_0$ has order dividing two. The images of $r_1,r_2$ are the same by conjugacy by $t$. Since these three involutions generate $G(c)$, its field image has order dividing two. Hence $t$ is projectively linear.

### Linear projective involutions

Suppose $r_0$ has trivial field component. A linear lift $R$ satisfies $R^2=\lambda I$. A fixed projective point gives an eigenvalue $\mu\in\mathbb F_q^\times$ with $\mu^2=\lambda$, so we can rescale to $R^2=I$. In odd characteristic, the two eigenspaces have positive dimensions $a,b$ with $a+b=d$. The fixed-point count is $s_a(q)+s_b(q)\le s_{d-1}(q)+1$. To see the bound, for $a\ge b>1$ transferring one dimension from $b$ to $a$ increases the sum by $q^a-q^{b-1}$. In characteristic two, $R-I$ is nonzero and square-zero, and the fixed lines are those in its kernel. There are at most $s_{d-1}(q)$ of them.

For $q>3$, even the bound $s_{d-1}(q)+1$ is smaller than the required count, since

```math
\frac{s_d(q)+2}{3}-\bigl(s_{d-1}(q)+1\bigr)=\frac{q-3}{3}s_{d-1}(q)>0.
```

For $q=2$, let $m=\dim\ker(R-I)$ and $e=d-m\ge1$. The required equality is $3(2^m-1)=2^d+1$, hence $2^m(3-2^e)=4$. Thus $e=1$, $m=2$, $d=3$, and $n=7$.

For $q=3$, lift $t$ to $T$ with $T^3=I$ by rescaling, using that cubing permutes $\mathbb F_3^\times$. Then $(T-I)^3=0$ and its fixed lines are precisely the lines in $\ker(T-I)$. There is exactly one such line. The nilpotent Jordan form therefore has one block of size at most three, so $d=2$ or $3$. Degree four has already been treated, leaving degree thirteen.

For $d=3$ and $q=2,3$, the field automorphism group is trivial and every projective linear class has a determinant-one representative, since cubing permutes $\mathbb F_q^\times$. Thus the lower and upper groups in the projective alternative are both $\mathrm{PSL}_3(q)$ in those cases.

### Semilinear involutions and the degree-ten exclusion

If $r_0$ has nontrivial field component, it is the order-two automorphism $\sigma(x)=x^s$ of $\mathbb F_q$, where $q=s^2$. A lift $S$ satisfies $S^2=\lambda I$. On a fixed line choose $v\ne0$ with $Sv=av$. Then $\lambda=a\sigma(a)$, so replacing $S$ by $R=a^{-1}S$ gives $R^2=I$.

Write $`U=\{v:Rv=v\}`$ and choose $u\in\mathbb F_q\setminus\mathbb F_s$. Every vector $v$ can be written uniquely as $ux+y$ with $x,y\in U$. Indeed, the choices

```math
x=\frac{v-Rv}{u-\sigma(u)},\qquad y=v-ux
```

are fixed by $R$, and applying $R$ to any such decomposition forces these choices. Thus $\dim_{\mathbb F_s}U=d$. On any invariant line $Rv=bv$ implies $b\sigma(b)=1$. The ratios $h/\sigma(h)$ exhaust the norm-one subgroup, since their kernel in $\mathbb F_q^\times$ is $\mathbb F_s^\times$ and their image and the norm-one subgroup both have order $s+1$. Choosing $h/\sigma(h)=b$ makes $hv$ a fixed vector. Nonzero fixed vectors on the same line differ by an $\mathbb F_s^\times$-scalar. The number of fixed projective points is therefore $s_d(s)$.

Equating this with $(s_d(s^2)+2)/3$ gives

```math
\sum_{j=1}^{d-1}s^j(s^j-3)=0.
```

For $d=2$ this forces $s=3$. For $d\ge3$, the first two terms sum to $-2+4>0$ at $s=2$, and all later terms are positive. For $s\ge3$ every term is nonnegative and the second is positive. The only candidate is $d=2,q=9,n=10$.

Write the normalized lift in this candidate as $A\sigma$. Then $A\sigma(A)=I$, so the determinant of $A$ has norm one in $\mathbb F_9^\times$. This norm kernel has order four and is the subgroup of squares. The determinant square class of the matrix part defines a homomorphism on $\mathrm{P}\Gamma\mathrm{L}_2(9)$, because changing a lift multiplies the determinant by a square and field automorphisms preserve square classes. This homomorphism is trivial on $r_0$ and on the order-three element $t$. It is therefore trivial on $G(c)=\langle r_0,t\rangle$. A diagonal matrix with one nonsquare entry and one entry $1$ gives a nontrivial value in $\mathrm{PGL}_2(9)$, contrary to the lower inclusion in Jones’s theorem.

### The two projective actions

For $k=2$ and $c=01$, label the centre by the vector $111$ over $\mathbb F_2$ and use the triples $(110,011,101)$ and $(010,001,100)$ at depths one and two. Let $T$ send the standard basis vectors $e_1\mapsto e_2\mapsto e_3\mapsto e_1$. It induces $t$. The matrix $R=I+E_{31}$, with $E_{ij}$ the matrix unit in row $i$, column $j$, induces $`r_0=(1\,2)(6\,7)`$. Its two conjugates by powers of $T$ induce $r_1,r_2$ and are $I+E_{12},I+E_{23}$. The elementary commutator identity

```math
[I+aE_{ij},I+bE_{j\ell}]=I+abE_{i\ell}\qquad(i,j,\ell\text{ distinct})
```

gives the other three elementary transvections. Row reduction then gives $\mathrm{SL}_3(2)$. Its projective image is $\mathrm{PSL}_3(2)$ of order $(8-1)(8-2)(8-4)=168$. The alternate abstract name $\mathrm{PSL}_2(7)$ is the usual exceptional isomorphism. [ATLAS, L₃(2) = L₂(7)](https://brauer.maths.qmul.ac.uk/Atlas/v3/lin/L27/)

For $k=4$ and $c=0121$, use the following determinant-one matrices over $\mathbb F_3$ and let $o=[1,0,0]$.

```math
T=\begin{pmatrix}1&1&0\\0&1&1\\0&0&1\end{pmatrix},\qquad
R=\begin{pmatrix}0&1&2\\0&2&0\\2&2&0\end{pmatrix}.
```

| Depth $j$ | $A_j$ | $B_j=TA_j$ | $C_j=T^2 A_j$ |
| --- | --- | --- | --- |
| 1 | $[0,0,1]$ | $[0,1,1]$ | $[1,2,1]$ |
| 2 | $[2,1,0]$ | $[0,1,0]$ | $[1,1,0]$ |
| 3 | $[2,0,1]$ | $[2,1,1]$ | $[0,2,1]$ |
| 4 | $[2,2,1]$ | $[1,0,1]$ | $[1,1,1]$ |

These are distinct projective points. Direct multiplication gives $T^3=R^2=I$. The induced permutations are $t$ and $`r_0=(o\,A_1)(B_2\,B_3)(C_1\,C_2)(C_3\,C_4)`$, respectively. The conjugates of $R$ by $T,T^2$ induce the other two colour permutations. To check generation directly, put $g_0=R$, $g_1=TRT^2$ and $g_2=T^2RT$. In the following words a digit $h$ denotes $g_h$, and matrix factors are written in multiplication order.

| Matrix | Word |
| --- | --- |
| $I+E_{12}$ | $102012021021$ |
| $I+E_{23}$ | $021021201210$ |
| $I+E_{31}$ | $01201021012021$ |
| $I+E_{13}$ | $0212010201210$ |
| $I+E_{21}$ | $02101210202$ |
| $I+E_{32}$ | $12102021021$ |

In both fields, powers of the six elementary transvections give all elementary row additions. Signed row switches and reciprocal scalings of two rows are also products of row additions. In a two-row coordinate plane write $E_{ij}(a)=I+aE_{ij}$. Then $U(a)=E_{12}(a)E_{21}(-a^{-1})E_{12}(a)$ has rows $(0,a)$, $(-a^{-1},0)$, and $U(a)U(-1)=\operatorname{diag}(a,a^{-1})$ in that plane. These operations reduce every determinant-one matrix to the identity. Thus the three lifts generate $\mathrm{SL}_3(3)$ in the degree-thirteen case. A linear map fixing every projective point is scalar, as seen by testing the coordinate lines and the lines spanned by sums of pairs of basis vectors. This identifies the projective group as $\mathrm{PSL}_3(3)$ of order $(27-1)(27-3)(27-9)/2=5616$. Both exceptional group orders are smaller than $|A_n|$ in their respective degrees. [ATLAS, L₃(3)](https://brauer.maths.qmul.ac.uk/Atlas/v3/lin/L33/)

### All other words in degree thirteen

For the normalized words of length four, the components obtained by keeping only colours $0,1$ are paths or isolated vertices. The same forest calculation gives one cycle of $r_0r_1$ per component. Counting vertices in these components yields the following lengths, including the fixed point.

| Word | Cycle lengths of $a=r_0r_1$ | Test |
| --- | --- | --- |
| $0101$ | $6,2,2,2,1$ | $a^2$ has order three and fixes seven points |
| $0102$ | $5,3,2,2,1$ | The order of $a$ is divisible by five |
| $0120$ | $4,3,3,2,1$ | $a^4$ has order three and fixes seven points |
| $0121$ | $4,4,2,2,1$ | The projective action above applies |

The order $5616=2^4 3^3 13$ excludes the second row from $\mathrm{PSL}_3(3)$. Any order-three element in this projective group lifts after rescaling to a nonidentity unipotent matrix with fixed-space dimension one or two. Its fixed-point count is therefore one or four, excluding the first and third rows.

For every case outside the two exceptional orbits we have exhausted the alternatives for a group lacking $A_n$. Thus $A_n\le G(c)$. The sign of each colour permutation is $(-1)^k$, so $G(c)=A_n$ for even $k$ and $G(c)=S_n$ for odd $k$.

## Falsifier

For $k=4$, the first arm $0101$ yields $A_{13}$ even though $0121$ yields $\mathrm{PSL}_3(3)$ in the same degree. The two distinct colour orbits and the cycle table give a concrete test of the colouring condition.

## Evidence

The proof uses Jones’s published classification of primitive permutation groups with a full cycle, which depends on the classification of finite simple groups. Lean evidence for all positive lengths covers the full cycle and primitivity of the rotation-generated extension. Separate Lean certificates cover the concrete cycle decompositions and matrix identities in degrees seven and thirteen. The published classification and the deductions giving the universal conjecture are established in the written proof. [Delaby source and related literature](../Library/FiniteGroups/delaby2026trialities.md) · [Jones’s classification](../Library/FiniteGroups/jones2014primitivecycle.md) · [Issue #37413](https://github.com/the-omega-institute/trureturing/issues/37413)

## Triage

The theorem proves Conjecture 7.2 for every positive length and admissible colouring, including the parity refinement and the exact colouring orbit at each exceptional degree.

## ASSUMED-UNVERIFIED

Historical first-proof priority remains unverified. Delaby already identifies the two exceptional examples and proves results for two selected geometry families in §§5–6. The written proof settles the permutation-group classification. Conjecture 7.1 has separate geometry requirements. [Delaby, §§5–7](https://arxiv.org/pdf/2607.19230v1)
