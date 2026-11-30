# Exact elimination in a three-scale right-angle experiment

The short right-angle expansion gives a second-order normal response and a third-order planar response. In the remaining planar direction the cubic terms cancel. With aspect ratio $r$, the quadratic and quartic coefficients of $c/\sin c$ are $(1+r^2)/6$ and $(7r^4-6r^2+7)/360$. Multiplying by the sine-cosine coordinates gives cubic coefficients $-r^2/3,-r/3$, and the fifth-order coefficient of $H_e-rH_f$ is $r^2(r^2-1)/45$. The analytic Taylor expansions come from the stated short-arc model. The module checks their coefficient products.

For three arbitrary scale points $0<x<y<z$, set $w(a,b)=a^2b^2(b-a)$. To remove the freely adjustable quadratic and cubic responses, minimize the maximum of $|R(t)|$ on those scales, where $R(t)=t^5-At^2-Bt^3$. The signed row $(w(y,z),-w(x,z),w(x,y))$ annihilates both adjustable columns. Its value on the fifth-power column is
$$N=x^2y^2z^2(y-x)(z-x)(z-y)(x+y+z).$$
Write $S=w(y,z)+w(x,z)+w(x,y)$. Feasibility at a prescribed tolerance $E$ is equivalent to $N\le ES$. Necessity follows by applying the row to the three inequalities. To attain the converse, choose $A,B$ putting $R(x)=N/S$ and $R(y)=-N/S$. The row identity forces $R(z)=N/S$. For the scales $1,2,3$ this gives $216/29$.

For the continuum design, the residual $P_s(t)=t^5-5(1+s+s^2)t^3/3+5s(1+s)t^2/2$ has derivative $5t(t-s)(t-1)(t+1+s)$. Its two stationary values at $s,1$ sum to $-(s+1)(4s^4-9s^3+4s^2-9s+4)/6$. The quartic equals $s^2(4v^2-9v-4)$ at $v=s+1/s$. These exact identities underlie the alternating three-point design on the normalized interval.

[Short-arc phase and its small-angle expansion](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7268148480) · [Three-scale design](https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7268188402)
