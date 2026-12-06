# A normal form for signed cut matrices

## Abstract

Rational rank of the decoded two-replica character matrix.

The star denotes the algebraic dual over the indicated field. For a set of states, Option consists of the tagged states some and the failed decode none.

**Theorem 1.1 (Exact rational rank with zero padding and signed copies).**

$$\begin{aligned}&\forall D,U,V\quad \text{finite vector spaces over }\mathbb{F}_{2},\quad \forall M,N\quad \text{finite sets },\\&\forall B:U\times V\to\mathbb{F}_{2}\quad \text{bilinear },\\&B_{\operatorname{lin}}:U\to V^{*},\quad u\mapsto (v\mapsto B\left(u, v\right)),\\&I:=D^{2}\times U^{2},\quad J:=D^{2}\times V^{2},\\&\forall \operatorname{row}:M\to\operatorname{Option}\left(I\right),\quad \operatorname{col}:N\to\operatorname{Option}\left(J\right),\\&\forall s:M\to\mathbb{F}_{2},\quad t:N\to\mathbb{F}_{2},\\&\forall r:I\to M,\quad c:J\to N,\quad \text{with }\\&(\forall i\in I,\operatorname{row}\left(r\left(i\right)\right)=\operatorname{some}\left(i\right))\land(\forall j\in J,\operatorname{col}\left(c\left(j\right)\right)=\operatorname{some}\left(j\right)),\\&\operatorname{sgn}:\mathbb{F}_{2}\to\mathbb{Q},\quad \operatorname{sgn}\left(0\right)=1,\quad \operatorname{sgn}\left(1\right)=-1,\\&R:=\operatorname{rawFourState}\left(B, \operatorname{row}, \operatorname{col}, s, t\right)\in\mathbb{Q}^{M\times N},\\&\text{entries for }(m,n)\in M\times N:\\&R_{m,n}=\begin{cases}\operatorname{sgn}\left(s\left(m\right)\right)\,\operatorname{sgn}\left(B\left(u_{1}, v_{2}\right) + B\left(u_{2}, v_{1}\right)\right)\,\operatorname{sgn}\left(t\left(n\right)\right)&\begin{aligned}&\text{if }\operatorname{row}\left(m\right)=\operatorname{some}\left((d,u)\right)\\&\text{and }\operatorname{col}\left(n\right)=\operatorname{some}\left((d,v)\right)\end{aligned}\\0&\text{otherwise }\end{cases},\\&\operatorname{rank}_{\mathbb{Q}}\left(R\right) = 4^{\operatorname{dim}_{\mathbb{F}_{2}}\,D + \operatorname{dim}_{\mathbb{F}_{2}}\,\operatorname{im} B_{\operatorname{lin}}}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MarkedBinaryFlows/CutRank.rank_rawFourState` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The decoder sections ensure that every model row and column occurs. Each matching pair of interface labels gives a block whose distinct character rows are orthogonal. The side signs are rational units, so they preserve rank.

**Theorem 1.2 (Cut rank in systematic coordinates).**

$$\begin{aligned}&\forall K\quad \text{field },\\&\forall X,T,Z\quad \text{finite dimensional vector spaces over }K,\quad \forall V\quad \text{vector space over }K,\\&\forall M:X\to V,\quad A:X\to T^{*},\quad P:T\to Z\quad \text{linear },\\&P^{*}:Z^{*}\to T^{*},\quad f\mapsto f\circ P,\\&F:=\begin{pmatrix}A&P^{*}\\M&0\end{pmatrix}:X\times Z^{*}\to T^{*}\times V,\\&G:\ker M\to(\ker P)^{*},\quad x\mapsto (t\mapsto A\left(x\right)\left(t\right)),\\&\operatorname{dim}_{K}\,\operatorname{im} F = (\operatorname{dim}_{K}\,(X\times T) - \operatorname{dim}_{K}\,\ker M - \operatorname{dim}_{K}\,\ker P) + \operatorname{dim}_{K}\,\operatorname{im} G\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MarkedBinaryFlows/CutRank.systematic_cut_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In systematic coordinates the two parity maps go from opposite information coordinates to parity coordinates across the cut. The restricted map pairs their kernels by evaluating A on those subspaces.

## References

- Truth anchor: `D5/S3/Combinatorics/MarkedBinaryFlows/CutRank.rank_rawFourState`
- Truth anchor: `D5/S3/Combinatorics/MarkedBinaryFlows/CutRank.systematic_cut_rank`
