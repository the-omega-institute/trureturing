# Second moments on an unbounded dictionary with a gap

Let a real dictionary $S$ contain $p<q$ and omit $(p,q)$. Fix a mean $p<v<q$. Every finitely supported probability on $S$ with this mean has second moment $m\ge(p+q)v-pq$, since $(x-p)(x-q)$ is nonnegative on $S$. The endpoint masses $(q-v)/(q-p)$ and $(v-p)/(q-p)$ attain the chord.

If $S$ is unbounded above, every larger second moment also occurs. Choose $r\in S$ greater than both $q$ and $(m-pv)/(v-p)$. The law on $p,r$ of mean $v$ has second moment $(p+r)v-pr\ge m$. Interpolating it with the law on $p,q$ realizes $m$ on at most three dictionary points. The Lean theorem gives the corresponding nonnegative three weights and verifies all three moment equations.

For the first two shared-clock readings, put $D(z)=(z+1)(z+4)$ and divide the original weights by $D$, then normalize. If $M_k=E[z^k/D(z)]$ and the squared scale is $s>0$, the squared-height dictionary requires mean $v=sM_1/M_0$ and second moment $m=s^2M_2/M_0=\chi v^2$ with $\chi=M_0M_2/M_1^2$. The gap criterion becomes $\chi v^2-(p+q)v+pq\ge0$. An application to an infinite accepted-zero dictionary must separately establish that it is unbounded. For a bounded dictionary the outer support also gives the usual Bhatia–Davis upper bound.
