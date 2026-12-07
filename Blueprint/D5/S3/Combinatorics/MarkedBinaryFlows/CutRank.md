# A normal form for signed cut matrices

## Abstract

Rational rank of the decoded two-replica character matrix.

The star denotes the algebraic dual over the indicated field. For a set of states, Option consists of the tagged states some and the failed decode none. Rank is the dimension of the image of the matrix map from the finite column space into the space of rational functions on the rows.

**Theorem 1.1 (Exact rational rank with zero padding and signed copies).**

$$\begin{aligned}&\forall D,U,V\quad \text{vector spaces over }\mathbb{F}_{2},\quad \forall M\quad \text{a set },\quad \forall N\quad \text{a finite set },\\&\forall B:U\times V\to\mathbb{F}_{2}\quad \text{bilinear },\\&B_{\operatorname{lin}}:U\to V^{*},\quad \forall x\in U,y\in V,\quad B_{\operatorname{lin}}\left(x\right)\left(y\right)=B\left(x, y\right),\\&I:=D^{2}\times U^{2},\quad J:=D^{2}\times V^{2},\\&I_{\operatorname{char}}:=D^{2}\times \operatorname{im} \operatorname{replicaPairing}\left(B\right),\\&\forall u\in U^{2}, v\in V^{2},\quad \operatorname{replicaPairing}\left(B\right)\left(u\right)\left(v\right)=B\left(u_{1}, v_{2}\right) + B\left(u_{2}, v_{1}\right),\\&\operatorname{compress}\left(B\right):I\to I_{\operatorname{char}},\quad \forall (d,u)\in I,\operatorname{compress}\left(B\right)\left(d, u\right)=(d,\operatorname{replicaPairing}\left(B\right)\left(u\right)),\\&\forall \operatorname{row}:M\to\operatorname{Option}\left(I\right),\quad \operatorname{col}:N\to\operatorname{Option}\left(J\right),\\&\forall s:M\to\mathbb{F}_{2},\quad t:N\to\mathbb{F}_{2},\\&\forall r:I_{\operatorname{char}}\to M,\quad c:J\to N,\quad \text{with }\\&(\forall i\in I_{\operatorname{char}},\operatorname{map}\left(\operatorname{compress}\left(B\right), \operatorname{row}\left(r\left(i\right)\right)\right)=\operatorname{some}\left(i\right))\land(\forall j\in J,\operatorname{col}\left(c\left(j\right)\right)=\operatorname{some}\left(j\right)),\\&\operatorname{sgn}:\mathbb{F}_{2}\to\mathbb{Q},\quad \operatorname{sgn}\left(0\right)=1,\quad \operatorname{sgn}\left(1\right)=-1,\\&R:=\operatorname{rawFourState}\left(B, \operatorname{row}, \operatorname{col}, s, t\right)\in\mathbb{Q}^{M\times N},\\&\forall (m,n)\in M\times N,\\&R_{m,n}=0\quad \text{if }\operatorname{row}\left(m\right)=\operatorname{none}\quad \text{or }\operatorname{col}\left(n\right)=\operatorname{none},\\&\forall (d,u)\in I,\quad (e,v)\in J,\quad \text{with }\\&\operatorname{row}\left(m\right)=\operatorname{some}\left((d,u)\right)\quad \text{and }\operatorname{col}\left(n\right)=\operatorname{some}\left((e,v)\right),\\&R_{m,n}=\begin{cases}\operatorname{sgn}\left(s\left(m\right)\right)\,\operatorname{sgn}\left(B\left(u_{1}, v_{2}\right) + B\left(u_{2}, v_{1}\right)\right)\,\operatorname{sgn}\left(t\left(n\right)\right)&\text{if }d=e\\0&\text{otherwise }\end{cases},\\&\operatorname{rank}_{\mathbb{Q}}\left(R\right) = 4^{\operatorname{dim}_{\mathbb{F}_{2}}\,D + \operatorname{dim}_{\mathbb{F}_{2}}\,\operatorname{im} B_{\operatorname{lin}}}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MarkedBinaryFlows/CutRank.rank_rawFourState` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The column section embeds the model column states in the finite column set, forcing the label space and right vector space to be finite. The left space may be infinite because each model row depends only on its label and its character on the finite right space. After compression, the row section only needs to represent every label and every distinct row character in the range of the replica pairing. The displayed column section uses every raw evaluation state as a simple sufficient choice. The same lower-bound argument only needs a finite evaluation family whose character submatrix has full rank, so duplicate raw columns can be removed when such a spanning family is supplied. With all model spaces trivial, dropping either the compressed row coverage or the raw column coverage lets a decoder always fail on that side, making the matrix zero while the formula gives rank one. Distinct character rows are orthogonal within each block. The decoders give the upper bound, and their sections recover a signed copy of the character table for the reverse bound.

## References

- Truth anchor: `D5/S3/Combinatorics/MarkedBinaryFlows/CutRank.rank_rawFourState`
