# Finite character bounds from reflected readings

For each nonnegative integer degree $n$, let $C_n(x)=\sin((n+1)x)/((n+1)\sin x)$ at interior conjugacy angles. Its endpoint values are $1$ and $(-1)^n$. Use arbitrary finitely many degrees, including repetitions, with nonnegative coefficients $w_i$ summing to one. Write $f(x)=\sum_i w_iC_{n_i}(x)$. The negative central sector consists of the odd degrees. Let $W$ be their total weight and write $M(x)$ for the weighted character sum on those degrees.

The sine subtraction formula gives $C_n(\pi-x)=(-1)^n C_n(x)$. It follows that $f(x)-f(\pi-x)=2M(x)$ and $1-f(\pi)=2W$. Thus an observer with these three readings can recover $M(x)/W$ whenever the central contrast is positive. If $0<x<\pi$, $f(x)\le\epsilon$, $f(\pi-x)\ge0$, and $1-f(\pi)\ge h>0$ with $\epsilon\ge0$, then the ratio is at most $\epsilon/h$.

At least one positive-weight odd degree $n$ has $C_n(x)\le\epsilon/h$. Otherwise the weighted sum over the sector would be strictly larger than $W\epsilon/h$. Using $C_n(x)=\operatorname{sinc}((n+1)x)/\operatorname{sinc}(x)$ shows that this same witness satisfies the unscaled sinc bound. Strict concavity of sine on $[0,\pi]$ gives strict decrease of sinc on $(0,\pi]$. Hence for every $v\le\pi$ with $(\epsilon/h)\operatorname{sinc}(x)\le\operatorname{sinc}(v)$ some supported negative-central block has $(n+1)x\ge v$.

For concentration, suppose every supported negative-central block has character at least $b$. Fix $g>0$ and let $T$ be the total negative-central weight of blocks whose character at $x$ is at least $b+g$. Summing the pointwise lower bounds gives $bW+gT\le M(x)\le W\epsilon/h$. Therefore $T/W\le (\epsilon/h-b)/g$. At equality $b=\epsilon/h$, every such upper tail has zero weight.

[Short-arc rank with tolerance and central contrast](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7267360791)
