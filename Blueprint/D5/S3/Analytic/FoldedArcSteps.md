# Recovering the step from unordered unsigned angles

Fix $n\ge3$ equally spaced samples with positive step $h$. Their signed arguments are $c+h(j-(n-1)/2)$ for $0\le j<n$. Negating the center and reversing indices gives the same unsigned multiset, so take $c\ge0$. Its largest member is $L=c+(n-1)h/2$. Reading the samples back from this endpoint gives $|L-jh|$. This representation also checks the arc restriction: all samples satisfy $|s+jh|\le\pi r$ precisely when $L\le\pi r$, including the boundary, when the coordinates are arclengths. In angular units divide the coordinates by $r$ and use $L\le\pi$. The theorem concerns the absolute arguments in a single such chart. [Unordered tangent readings](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7266938332)

Suppose two such multisets agree, with positive steps $x,y$. Their endpoints coincide because each record attains its own maximum. Write $S_k(h)=\sum_{j=0}^{n-1}|L-jh|^k$. Equality up to a permutation gives $S_2(x)=S_2(y)$ and $S_4(x)=S_4(y)$. The closed sums can be obtained by adding the last sample and expanding the even power. For $x\ne y$, the quadratic identity factors as
$$6(S_2(x)-S_2(y))=n(n-1)(x-y)((2n-1)(x+y)-6L).$$
Substitute the resulting value of $L$ into the quartic identity. It factors exactly as
$$270(S_4(x)-S_4(y))=n(n-2)(n-1)(n+1)(2n-1)(x-y)(x+y)(x-2y)(2x-y).$$
The nonzero factors force one step to double the other. If the smaller step is $2a$, then $L=(2n-1)a$. Subtracting half the extent $(n-1)h/2$ gives the two possibilities $(c,h)=(na,2a)$ and $(a,4a)$. Equal steps give equal centers.

For the smaller step, the data read from the largest endpoint form the positive odd grid $(2n-1)a,(2n-3)a,\ldots,a$. The doubled step produces exactly those values in a different order. Its index $j$ maps to $2j$ when $2j<n$ and to $2n-1-2j$ otherwise. The images on these two branches have opposite parity. Each branch is injective, giving a permutation of the $n$ sample positions. The admissible bound is $(2n-1)a\le\pi r$ in arclength units and $(2n-1)a\le\pi$ in angular units.
