# The conductor and the omitted Euler factors

## Abstract

An effective endpoint for nonprincipal Dirichlet L-functions

Let q be a positive natural number and χ a nonprincipal complex Dirichlet character modulo q. Write f for its conductor and ψ for its actual primitive inducing character. The extra primes are the distinct prime divisors of q that do not divide f. Put C equal to their sum of log(p)/(p−1). Repeated prime powers do not add terms to C.

**Theorem 1.1 (A positive effective bound at one).**

$$\forall q \in \operatorname{PositiveNaturals}\left(\right),\; \forall chi \in \operatorname{ComplexDirichletCharacters}\left(q\right),\; \operatorname{implies}\left(\operatorname{ne}\left(chi, 1\right), \operatorname{le}\left(\operatorname{div}\left(\operatorname{realExp}\left(\operatorname{neg}\left(1\right)\right), \operatorname{add}\left(\operatorname{add}\left(\operatorname{log}\left(\operatorname{natToReal}\left(\operatorname{conductor}\left(chi\right)\right)\right), \operatorname{finsetSum}\left(\operatorname{filter}\left(\operatorname{primeFactors}\left(q\right), (fun (p: \operatorname{Naturals}\left(\right)) \mapsto \operatorname{not}\left(\operatorname{dvd}\left(p, \operatorname{conductor}\left(chi\right)\right)\right))\right), (fun (p: \operatorname{Naturals}\left(\right)) \mapsto \operatorname{div}\left(\operatorname{log}\left(\operatorname{natToReal}\left(p\right)\right), \operatorname{sub}\left(\operatorname{natToReal}\left(p\right), 1\right)\right))\right)\right), 5\right)\right), \operatorname{norm}\left(\operatorname{LFunction}\left(chi, 1\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DirichletLValue/EffectiveEndpoint.nonprincipal_effective_lvalue` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every such χ satisfies exp(−1)/(log(f)+C+5) ≤ ‖L(1,χ)‖. The conclusion includes primitive and imprimitive, real and nonreal characters. Nonprincipality is the only restriction on χ.

For its primitive nonprincipal parent ψ and real t≥1, set G(t)=log‖completion(ψ,t)‖ and D(t)=G′(t). The complete multiplicity-weighted resolvent from DirichletTrivialZeros, together with LFunction_eq_zero_re from D5/S3/Zeros/GRH, gives D(t)=Σρ mρ(t−1/2)/((t−1/2)²+(Im ρ)²). This uses ordinary Dirichlet GRH for ψ. It does not require Dedekind or Kummer GRH, a real character, paired ordinates or simple zeros.

For 1≤σ≤5/4 and 7/6≤t≤19/6, put u=σ−1/2, b=t−1/2 and x=(Im ρ)². The kernel comparison u/(u²+x)≤2b²/(b²+x) follows because its cleared difference is ub²(2u−1)+(2b²−u)x≥0. Summation gives D(σ)≤(2t−1)D(t). The function G(t)−D(σ)log(2t−1)/2 is increasing, so D(σ)log(2)≤G(19/6)−G(7/6). Since log(2)≥2/3, D(σ)≤3(G(19/6)−G(7/6))/2.

In the completion secant, the two Gamma arguments differ by one. The recurrence therefore gives the exact Gamma increment log((7+6a)/12), where a is the parity of ψ. The Euler-series majorants give ‖L(19/6,ψ)‖≤19/13 and ‖1/L(7/6,ψ)‖≤7. Combining the resulting log(133/13)<12/5 with the short Gamma increment bounds yields log‖L(1+δ,ψ)‖−log‖L(1,ψ)‖≤δ(log(f)+4), for 0<δ≤1/4. The negative log(π) normalization is retained when checking both parity constants.

The exact primitive-parent factorization adds at most δC to this logarithmic increment. The inverse Möbius series is anchored to the original character χ, giving ‖L(1+δ,χ)‖≥δ/(1+δ). Choose δ=1/(log(f)+C+4). The increment is at most one and δ/(1+δ)=1/(log(f)+C+5), which proves the stated endpoint.

This is an explicit endpoint estimate. It does not assert a lower bound with a log-log conductor denominator, nor a uniform improvement over all other effective bounds. The proof uses the classical completion, Gamma recurrence and inverse Dirichlet-series methods.

## References

- Truth anchor: `D5/S3/Arith/DirichletLValue/EffectiveEndpoint.nonprincipal_effective_lvalue`
- Dependency: [D5/S3/Analytic/Boundary/LogNormDirectionalDerivative](../../Analytic/Boundary/LogNormDirectionalDerivative.md)
- Dependency: [D5/S3/CharacterSums/DirichletTrivialZeros](../../CharacterSums/DirichletTrivialZeros.md)
- Dependency: [D5/S3/Zeros/GRH](../../Zeros/GRH.md)
