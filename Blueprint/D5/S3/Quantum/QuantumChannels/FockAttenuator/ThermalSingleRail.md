# Thermal single-rail partial transpose

A reference qubit is correlated with the vacuum and one-quantum input states. The received vacuum has mean occupation $n$, the power transmission is $\eta$, and the preserved adjacent coherence amplitude, in a local phase frame, is $v$. Use $g=1+n$, $r=n/g$, and $t=\eta/g$. The amplifier after pure loss gives reference-zero population $r^m/g$ and reference-one population $[(1-t)r^m+t m r^{m-1}/g]/g$, with the term proportional to $m$ zero at $m=0$. The coherent entry between receiving levels $m$ and $m+1$ is $v\sqrt{t(m+1)/g}\,r^m/g$ before the common Bell-state factor of one half.

Transposing the reference swaps adjacent coherences into two-dimensional blocks. Each block joins reference zero at level $m+1$ to reference one at level $m$. The singleton at reference zero and vacuum is nonnegative. The expectation on a complex vector is the sum of the real quadratic forms on its real and imaginary parts.

For each block, the determinant after common rescaling by $2g$ is
$$
\frac{r^{2m}}{g^2}\big[n(g-\eta)-v^2\eta+\eta m(1-v^2)\big].
$$
The prefactor is positive at $m=0$, as well as at all $m$ when $n>0$. With $v^2\le1$, the bracket is nondecreasing in $m$. Any finite collection of the consecutive blocks starting at $m=0$ has a negative direction exactly when $v^2\eta>n(1+n-\eta)$. The polynomial coefficient formula covers $n=0$ without a limiting convention for the determinant.
