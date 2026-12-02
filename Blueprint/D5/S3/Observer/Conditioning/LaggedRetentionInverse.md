# Recovering installation and clock memory from two lagged covariances

## Abstract

Which adjacent and second-lag covariances arise from two independent memory rates, and which higher moments do they predict?

Fix known a,b>0. The mathematical inputs to the inverse are the two-channel lag law Cₖ=ρᵏ(a+bηᵏ) for k≥1 and the cubic readout T=ρ²H(1−η,η), where H(u,v)=h₀u²+2h₁uv+h₂v². The installation and height retention rates satisfy 0<ρ≤1 and 0≤η≤1. The theorem accepts arbitrary real h₀,h₁,h₂.

For a stationary click experiment realizing these inputs, let I and H have product stationary law. The installation and height use independent retain-or-redraw chains. Across times and coordinates the retention coins, stationary redraws and initial states are jointly independent, with emissions independent given the hidden trajectory. Let g(I,H) be the conditional click probability minus its stationary mean. Require E_I[g(I,h)]=0 for each sampled height h, up to a set of stationary measure zero. Write q(I)=E_H[g(I,H)], a=E[q²] and a+b=E[g²]. An intervening installation redraw makes the endpoint product average zero conditional on heights. Given installation retention throughout, the endpoint product has expectation a+b if the height also survives and a otherwise. This yields the two-channel lag formula.

For three consecutive centered emissions, an installation redraw in either gap isolates an endpoint installation and its conditional mean vanishes at that height. If the installation survives both gaps, the four height-retention patterns give h₀=E[q³], h₁=E[g²q] for either one retained gap, and h₂=E[g³]. Their probabilities give H(1−η,η). The use of independent Bernoulli emission randomness conditional on the full trajectory permits replacing products of centered clicks at different times by products of g.

Write X=C₁, Y=C₂ and m=a+b. Set D=√((mY−X²)/(ab)), taking the real square root to be zero on negative input, as in Lean. The discriminant inequality below excludes every such input. The feasibility test Φ(X,Y) is the conjunction X>0, X²≤mY, aD≤X and X+bD≤m. Define U=(X+bD)/m and V=(X−aD)/m. On the feasible region U is positive. The fitted rates are F(X,Y)=(U,V/U). Define z=D/X, r=(1+bz)/m and s=(1−az)/m there. The three displayed normalized readings Y/X², T/X² and C₃/X³ are asserted for every pair satisfying Φ(X,Y). In the display P(X,Y) denotes the set of physical rate pairs with first lag X and second lag Y.

**Theorem 1.1 (Physical image, unique rate pair and normalized higher readings).**

$$\begin{aligned}&\operatorname{nonempty}(P)\Leftrightarrow \phi(X,Y)\\&p\in P\Rightarrow p=F(X,Y)\\&\phi \Rightarrow F\in P,\quad F=(Xr,\frac{s}{r})\\&\phi \Rightarrow \frac{Y}{X^2}=\frac{1}{m}+\frac{ab}{m}z^2\\&\phi \Rightarrow \frac{T}{X^2}=H(z,s),\quad \frac{C_3}{X^3}=ar^3+bs^3\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/LaggedRetentionInverse.lagged_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two decay rates are U=ρ and V=ρη. Their first and second weighted power sums are X=aU+bV and Y=aU²+bV². Subtracting the squared first sum yields mY−X²=ab(U−V)². Physical ordering selects D=U−V, including D=0 when η=1. Solving the first sum and this difference gives U and V. The four feasibility inequalities ensure a real difference, U>0, V≥0 and U≤1. Conversely the recovered U,V reproduce both moments. At η=0 the lower rate V is zero. Dividing the difference and both recovered rates by X yields z,r,s and the normalized quadratic and cubic readings.

The six-prime, 64-address experiment motivates the question of distinguishing routes after fitting their retention rates. The inverse here applies to each candidate route after its coefficients and model laws have been supplied. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7336987798

## References

- Truth anchor: `D5/S3/Observer/Conditioning/LaggedRetentionInverse.lagged_inverse`
