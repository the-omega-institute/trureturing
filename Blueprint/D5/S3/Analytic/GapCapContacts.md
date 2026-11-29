# Equality and concentration at a moment cap

Let $A$ be a finite set of lower contacts and let $G$ be a finite collection of open gaps $(p,q)$ with $p\le q$. Every positive-weight dictionary node $x_i$ lies above each $a\in A$, outside each gap and at or below a prescribed cap $L$. Set
$$H(x)=\prod_{a\in A}(x-a)\prod_{(p,q)\in G}(x-p)(x-q).$$
Each paired factor is nonnegative on the admissible nodes. Therefore
$$L\sum_i w_iH(x_i)-\sum_i w_ix_iH(x_i)=\sum_i w_i(L-x_i)H(x_i)\ge0.$$
Equality holds precisely when every positive-weight node is the cap, a lower contact, or an endpoint of one of the gaps. This includes the case in which $\sum_i w_i H(x_i)=0$. For a set of nodes on which $(L-x_i)H(x_i)\ge\eta>0$, the same identity bounds their total weight by the moment slack divided by $\eta$.

A single gap gives a cubic capped test. Adding one lower contact gives the quartic test used for four shared-clock readings. Two gaps give a quartic factor before multiplication by the cap. With the cap multiplier their test requires a fifth raw moment. In an arithmetic application the gaps and the cap must first be verified for the selected dictionary. The result characterizes the supports of laws attaining the bound and leaves the existence of a particular interpolating law to its weights and moment equations.
