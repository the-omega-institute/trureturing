# Signed sums on marked binary spaces

## Abstract

Exact integer background elimination for marked binary flows.

The integer character $c:\mathbb{F}_{2}\to\mathbb{Z}$ has values $c\left(0\right) = 1$ and $c\left(1\right) = -1$. For a binary pairing write $s_{B}\left(u, v\right):=c\left(B\left(u, u\right)+B\left(v, v\right)+B\left(u, v\right)\right)$.

**Theorem 1.1 (The unmarked sum).**

$$\begin{aligned}&\forall V\quad \text{finite vector space over }\mathbb{F}_{2},\\&\forall B:V\times V\to\mathbb{F}_{2}\quad \text{bilinear },\\&\text{with }(\forall u,v\in V,B\left(u, v\right)=B\left(v, u\right)),\\&R_{V}\left(B\right):=\{r\in V\mid \forall t\in V, B\left(r, t\right)=0\},\\&\sum_{x\in V} \sum_{y\in V} s_{B}\left(x, y\right) = (-2:\mathbb{Z})^{\operatorname{dim}_{\mathbb{F}_{2}}\,V+\operatorname{dim}_{\mathbb{F}_{2}}\,R_{V}\left(B\right)}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MarkedBinaryFlows/Elimination.background_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Character orthogonality gives the absolute value. Rotation of a pair to (y,x+y) partitions the negative terms into triples and determines the sign modulo three. Symmetry is essential here. On two binary coordinates, multiply the first coordinate of the left input by the second coordinate of the right input. This pairing has a one-dimensional left kernel and background sum four. The symmetric formula would give minus eight.

**Theorem 1.2 (Coefficient of a pair of cosets).**

$$\begin{aligned}&\forall V\quad \text{vector space over }\mathbb{F}_{2},\\&\forall B:V\times V\to\mathbb{F}_{2}\quad \text{bilinear },\\&\text{with }(\forall u,v\in V,B\left(u, v\right)=B\left(v, u\right)),\\&\forall K\quad \text{finite subspace of }V,\quad \forall x,y\in V,\\&R_{K}\left(B\right):=\{r\in K\mid \forall t\in K, B\left(r, t\right)=0\},\\&\mathcal{C}_{B,K}\left(z\right):=\{z+a\mid a\in K, \forall k\in K,B\left(z + a, k\right)=0\}\quad (z\in V),\\&\text{choose }\ell_{B,K}\left(z\right)\in \mathcal{C}_{B,K}\left(z\right)\quad \text{for each }z\in V\quad \text{with }\mathcal{C}_{B,K}\left(z\right)\neq\varnothing,\\&\sum_{k\in K} \sum_{j\in K} s_{B}\left(x + k, y + j\right)\\&=\begin{cases}s_{B}\left(\ell_{B,K}\left(x\right), \ell_{B,K}\left(y\right)\right)\,(-2:\mathbb{Z})^{\operatorname{dim}_{\mathbb{F}_{2}}\,K+\operatorname{dim}_{\mathbb{F}_{2}}\,R_{K}\left(B\right)}&\text{if }\mathcal{C}_{B,K}\left(x\right)\neq\varnothing\land\mathcal{C}_{B,K}\left(y\right)\neq\varnothing,\\0&\text{if }\mathcal{C}_{B,K}\left(x\right)\neq\varnothing\land\mathcal{C}_{B,K}\left(y\right)=\varnothing,\\0&\text{if }\mathcal{C}_{B,K}\left(x\right)=\varnothing\end{cases}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MarkedBinaryFlows/Elimination.marked_fiber_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A coset survives when it meets the orthogonal complement of the background subspace. The surviving coefficient uses the phase of the two chosen representatives. Translating by a radical vector pairs opposite signs in each vanishing coefficient.

**Theorem 1.3 (Elimination for arbitrary weights).**

$$\begin{aligned}&\forall V\quad \text{a finite vector space over }\mathbb{F}_{2},\quad \forall M\quad \text{a vector space over }\mathbb{F}_{2},\\&\forall B:V\times V\to\mathbb{F}_{2}\quad \text{bilinear },\\&\text{with }(\forall u,v\in V,B\left(u, v\right)=B\left(v, u\right)),\\&\forall \pi:V\to M\quad \text{linear },\quad \forall S\quad \text{unital ring },\\&\forall w:M\times M\to S,\quad \iota_{S}:\mathbb{Z}\to S\quad \text{the canonical integer cast },\\&K:=\ker \pi,\quad R_{K}\left(B\right):=\{r\in K\mid \forall t\in K, B\left(r, t\right)=0\},\\&\mathcal{T}_{B,\pi}:=\{p\in M\mid \exists z\in V,\pi\left(z\right)=p\land(\forall k\in K,B\left(z, k\right)=0)\},\\&\text{the subtype of surviving labels is finite because each label has a lift in } V,\\&\text{choose }\ell_{B,\pi}:\mathcal{T}_{B,\pi}\to V\quad \text{with }\\&\forall p\in \mathcal{T}_{B,\pi},\quad \pi\left(\ell_{B,\pi}\left(p\right)\right)=p\land(\forall k\in K,B\left(\ell_{B,\pi}\left(p\right), k\right)=0),\\&\sum_{x\in V} \sum_{y\in V} \iota_{S}\left(s_{B}\left(x, y\right)\right)\,w\left(\pi\left(x\right), \pi\left(y\right)\right)\\&=(-2:S)^{\operatorname{dim}_{\mathbb{F}_{2}}\,K+\operatorname{dim}_{\mathbb{F}_{2}}\,R_{K}\left(B\right)}\,\sum_{p\in \mathcal{T}_{B,\pi}} \sum_{q\in \mathcal{T}_{B,\pi}} \iota_{S}\left(s_{B}\left(\ell_{B,\pi}\left(p\right), \ell_{B,\pi}\left(q\right)\right)\right)\,w\left(p, q\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MarkedBinaryFlows/Elimination.weighted_marked_elimination` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integer signs and the background scalar are central in every unital ring, so matrix-valued weights are allowed. The marking codomain need not be finite. Its surviving labels form a finite subtype because each surviving label has a lift in the finite space V, and the proof sums through the finite image of the marking. Summing by labels eliminates the background coordinates. The remaining sum ranges over ordered pairs of surviving labels. In a cycle space this applies to the polynomial obtained by retaining a separate variable on each marked edge.

## References

- Truth anchor: `D5/S3/Combinatorics/MarkedBinaryFlows/Elimination.background_eq`
- Truth anchor: `D5/S3/Combinatorics/MarkedBinaryFlows/Elimination.marked_fiber_eq`
- Truth anchor: `D5/S3/Combinatorics/MarkedBinaryFlows/Elimination.weighted_marked_elimination`
