# Finite exposure windows after independent random gaps

## Abstract

What distribution does an observer see after discarding independently drawn integer waiting times between exposures?

Let E be normalized expectation on a commutative real algebra of observables. On one clock boundary the installation stays with probability ρ and is redrawn with probability 1−ρ. The associated operator is Pᵤf=uf+(1−u)(Ef)1 at retention u. The gaps are independent draws from one clock and independent of the raw installation process. Their weights wₙ≥0 on the nonnegative integers sum to one. Set r=∑ₙwₙρⁿ. For probability laws on actual installations, take the observable algebra to be bounded measurable real functions, use integration for E and use indicator functions to read finite event probabilities. The algebraic statement only calls on linearity and E1=1.

**Theorem 1.1 (One effective retention for every finite observation window).**

$$\begin{aligned}&0\le\rho\le1 \Rightarrow (L(z) \Leftrightarrow z=r),\\&P_\rho^n=P_{\rho^n},\\&H(F,a)=E(aU_r(F)),\\&M_2=uE(fg),\quad M_3=uvE(fgh)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/HiddenGapExposures.hidden_gap_exposures` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here L(z) means that the exposure law holds with candidate coefficient z. Under 0≤ρ≤1, L(z) holds exactly when z=r. On the balanced two-point space take the centered contrast (1,−1). Its square has expectation one. The hidden one-gap covariance of this contrast equals z under L(z), and the forward identity evaluates the same covariance to r. This identifies the coefficient for the whole class of observable algebras. Outside the admissible range the implications in L carry no constraint on z. The superscript n on P denotes n-fold composition, including n=0. For a finite list F of later observations and an initial weight a, H sums a fresh independent gap at each list entry, propagating the current weight by P with its tagged retention before multiplying by the next observation. With no observation left it returns the expectation of the current weight. The fixed-retention backward recursion is Uᵣ([])=1 and Uᵣ(f::F)=Pᵣ(f Uᵣ(F)). The displayed identity gives the hidden-gap reading for every initial weight and finite list, and hence the exposed joint event probabilities at stationarity.

For two tagged steps the displayed second and third readings are E[f Pᵤg] and E[f Pᵤ(g Pᵥh)]. They require Ef=Eh=0; the middle observable g may have any mean. For hidden gaps the corresponding factors are r and r². Products of distinct observables allow, for example, different centered readouts at the three successive visits.

Composition multiplies the two retentions because the reset preserves constants and E1=1. For arbitrary weights a and b, E[(Pᵤa)b] and E[a(Pᵤb)] both equal uE[ab]+(1−u)(Ea)(Eb). In the induction on the word, the remaining likelihood is fixed after the first observation. The first gap then occurs only in this affine pairing, and its countable sum replaces ρⁿ by r. Absolute convergence follows from 0≤ρⁿ≤1. In the third reading, the reset branch at the first gap is killed by Ef=0 and at the second gap by Eh=0.

In the book experiment each route starts with a stationary Haar installation I. At each exposure the height and address are drawn afresh, independently of the other exposures and of the installation process. Conditional on the installation history, these fresh draws and the click trials are independent across visits. For route i, let Yᵢ be the binary click and pᵢ(I)=E[Yᵢ∣I] its probability after averaging over the fresh height and address. Both routes have mean μ=2/3. Center the conditional response by setting qᵢ(I)=pᵢ(I)−μ. Conditioning on the full installation history replaces a product of centered clicks at distinct exposures by the product of their qᵢ values. The installation moments used here are Vᵢ=E[qᵢ(I)²] and mᵢ=E[qᵢ(I)³], with expectation under the stationary law of I.

At the second-order crossing of the equal-duration one-turn and two-turn orthogonal waist paths, the book computes V₁=V₂>0 and m₁≠m₂ for the same readout rule in both routes. It treats a uniform height scan on [992,1008] and a discrete preparation on five selected zeros in that window. The respective ratios (m₁−m₂)/V₁² are approximately 2.09627462416575×10⁻⁶ and −0.0196814757616637. These are geometric inputs from the source experiment. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7338553370

The lag-one centered covariance of route i is rᵢVᵢ and its three-exposure centered reading is rᵢ²mᵢ. With the same effective rate r and distinct mᵢ, the difference is nonzero exactly when r>0. With route-specific rates the signed difference is r₂²m₂−r₁²m₁, nonzero exactly when the two scaled moments differ. If the lag-one exposed covariances agree and V₁=V₂>0, then r₁=r₂.

For the prime-power exposure clock, use weights proportional to Λ(n)n⁻ˢ for s>1 and give n=0 zero weight. For either route, ρ=0 gives r=0 for this clock. When both routes have zero base retention, both third readings vanish. When just one route does, the other contributes its own scaled third moment. For a general clock the zero-retention endpoint has r=w₀. The normalization and its near-permanent-retention asymptotics are in the source experiment. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7338637871

## References

- Truth anchor: `D5/S3/Observer/Conditioning/HiddenGapExposures.hidden_gap_exposures`
