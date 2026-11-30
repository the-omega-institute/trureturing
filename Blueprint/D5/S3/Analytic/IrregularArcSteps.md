# Sharp speed error from four unordered unsigned positions

Take the four real readings $|a+hT_i|$ at $T=(0,1,2,5)$, with an unknown signed start $a$ and nonnegative step $h$. Suppose a permutation matches these readings to those from $(b,k)$ with error at most $E$ in every coordinate. Then $|h-k|\le6E$. The increasing-order match is a permutation even for repeated readings, so its maximum angular difference satisfies $D\ge |h-k|/6$. [Irregular shutter times and the signed angle convention](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7267051127)

To prove the bound, exchange the records if needed so that $h\ge k$. For each match choose a sign $s_i$ so the signed residual has magnitude equal to the difference between the unsigned measurements in absolute value. If $s_i=s_j$, subtracting the two residuals cancels the starts and gives
$$h(T_j-T_i)-ks_i(T_{p(j)}-T_{p(i)})\le 2E.$$
For each of the 24 permutations and 16 sign patterns, the file checks an integer certificate. Give one same-sign pair weight $\ell$ and a second pair weight $3-\ell$, with $0\le\ell\le3$. The weighted sum reads $Ah+Bk\le6E$. Its coefficients satisfy $A\ge1$ and $A+B\ge0$, so $Ah+Bk-(h-k)=(A-1)(h-k)+(A+B)k\ge0$. In 380 cases a single jump works, and four cases use two jumps.

The bound is attained by $(a,h)=(-9/2,5/3)$ and $(b,k)=(-13/3,2/3)$. Their increasing records, with common denominator six, are $(7,17,23,27)/6$ and $(6,18,22,26)/6$. Their maximum discrepancy is $1/6$ and their speed difference is one. Multiplying the two parameter pairs by the same sufficiently small positive factor places the whole tracks inside the physical angular interval $[-\pi,\pi]$.

For equal records the bound first forces $h=k$. When $h>0$, equality of the second moments gives $(a-b)(a+b+4h)=0$. On the second branch the fourth-moment difference is $144(a+2h)h^3$, forcing $a=b=-2h$. Thus the positive speed and signed starting coordinate are both determined.
