# Recovering installation and clock memory from two lagged covariances

## Abstract

Which adjacent and second-lag covariances arise from two independent memory rates, and which higher moments do they predict?

Fix a route and a preparation with positive coefficients a and b. The instrument retains its installation with probability 0<ρ≤1 and its height with probability 0≤η≤1. With independent stationary redraws, its lag-k covariance is Cₖ=ρᵏ(a+bηᵏ). Here a is the mean square of the height-averaged centered click function on installations, and a+b is its full mean square. The two-channel covariance law is an input to the inverse below. For three consecutive clicks, write H(u,v)=h₀u²+2h₁uv+h₂v². The modeled third central moment is T=ρ²H(1−η,η). The four retention patterns for the two intervening clock gaps supply its three coefficients.

Write X=C₁, Y=C₂ and m=a+b. For arbitrary proposed readings set D=√((mY−X²)/(ab)). The feasibility test Φ(X,Y) is the conjunction X>0, X²≤mY, aD≤X and X+bD≤m. Define U=(X+bD)/m and V=(X−aD)/m. On the feasible region U is positive. The fitted rates are F(X,Y)=(U,V/U). Define z=D/X, r=(1+bz)/m and s=(1−az)/m there. The three displayed normalized readings Y/X², T/X² and C₃/X³ are asserted for every pair satisfying Φ(X,Y). In the display P(X,Y) denotes the set of physical rate pairs with first lag X and second lag Y.

**Theorem 1.1 (Physical image, unique rate pair and normalized higher readings).**

$$\begin{aligned}&\operatorname{nonempty}(P)\Leftrightarrow \phi(X,Y)\\&p\in P\Rightarrow p=F(X,Y)\\&\phi \Rightarrow F\in P,\quad F=(Xr,\frac{s}{r})\\&\phi \Rightarrow \frac{Y}{X^2}=\frac{1}{m}+\frac{ab}{m}z^2\\&\phi \Rightarrow \frac{T}{X^2}=H(z,s),\quad \frac{C_3}{X^3}=ar^3+bs^3\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/LaggedRetentionInverse.lagged_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two decay rates are U=ρ and V=ρη. Their first and second weighted power sums are X=aU+bV and Y=aU²+bV². Subtracting the squared first sum yields mY−X²=ab(U−V)². Physical ordering selects D=U−V, including D=0 when η=1. Solving the first sum and this difference gives U and V. The four feasibility inequalities ensure a real difference, U>0, V≥0 and U≤1. Conversely the recovered U,V reproduce both moments. At η=0 the lower rate V is zero. Dividing the difference and both recovered rates by X yields z,r,s and the normalized quadratic and cubic readings.

For the concrete Haar-installation experiment with six primes and 64 gate addresses, each candidate route and preparation gives its own a,b and third-moment coefficients. Comparing their predicted higher readings is a separate application of this inverse. The source computes the separation of complete ordered click distributions for those specific coefficient sets. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7336987798

## References

- Truth anchor: `D5/S3/Observer/Conditioning/LaggedRetentionInverse.lagged_inverse`
