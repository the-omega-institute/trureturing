# Uniform Fourier Clearing at the Level Prime

## Abstract

At stage zero, N^((j+1)fa) clears the jth Fourier iterate of every integral column.

Fix admissible data D for parameters P, the prime N of D, and an embedding I represented by PadicPlace N. Write E for its CM field, X for the stage-zero index set, f for the number of infinite places, a for the column-weight bound, and W for the complex Weyl coordinate space of weight kappa. A split model l means IsSplitLevel D.nonInducedPlaces N, using this same embedding I. Put d(S)=l.embedGL(diagN(D.InitIndex 0,S)), Dn=d(D.piPlaces), and F=fourierOp(D.nonInducedRep 0). The lattice Lambda(t) is the existing integralFormsAt D.Column t, and G(D,I,g,xi) is the existing stage-zero weylGauge. These definitions retain the actual stage-zero weight, local embedding, column space, conjugated translation and unnormalized Fourier sum.

**Theorem 1.1 (A common scalar dominates every diagonal weight).**

$$\forall P \in \operatorname{Parameters}\left(\right),\; \forall D \in \operatorname{Data}\left(P\right),\; \forall I \in \operatorname{PadicPlace}\left(\operatorname{N}\left(D\right)\right),\; \forall l \in \operatorname{Split}\left(D, I\right),\; \forall S \in \operatorname{Finset}\left(\operatorname{FinPlace}\left(\operatorname{E}\left(D\right)\right)\right),\; \forall g \in \operatorname{Gf}\left(\operatorname{E}\left(D\right), \operatorname{X}\left(D, 0\right)\right),\; \forall xi \in \operatorname{W}\left(D\right),\; \operatorname{G}\left(D, I, g, \operatorname{N}\left(D\right)^{\operatorname{f}\left(D\right) \operatorname{a}\left(D\right)}\cdot xi\right)\le \operatorname{G}\left(D, I, g\cdot \operatorname{d}\left(D, I, l, S\right)^{-1}, xi\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/GRH/New/Columns/UniformFourierClearing.weylGauge_pow_le_diagN` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The formula quantifies over every finite set S of finite places, every adelic point g, and every coordinate vector xi in W. Stage zero has determinant exponent zero. After inversion, the extra diagonal acts with entry N to exponent e_i(S), the sum of the final-row tableau weights at the selected infinite places. Each exponent lies between zero and fa: the total tableau weight at each place is at most a. Since the N-adic absolute value of N is less than one, N^(fa) has absolute value at most N^e_i(S), coordinate by coordinate. The supremum norm gives the bound. This controls individual coordinates; it does not infer elementary divisors from a determinant-index estimate.

**Theorem 1.2 (Every Fourier power has a uniform denominator).**

$$\forall P \in \operatorname{Parameters}\left(\right),\; \forall D \in \operatorname{Data}\left(P\right),\; \forall I \in \operatorname{PadicPlace}\left(\operatorname{N}\left(D\right)\right),\; \forall l \in \operatorname{Split}\left(D, I\right),\; \forall j \in \mathbb{N},\; \forall phi \in \operatorname{Stage}\left(D, 0\right),\; phi\in \operatorname{Lambda}\left(D, I, l, 1\right)\Rightarrow \operatorname{N}\left(D\right)^{(j+1)\operatorname{f}\left(D\right) \operatorname{a}\left(D\right)}\cdot \operatorname{F}\left(D, I, l\right)^{j}\left(phi\right)\in \operatorname{Lambda}\left(D, I, l, \operatorname{d}\left(D, I, l, \operatorname{piPlaces}\left(D\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/GRH/New/Columns/UniformFourierClearing.pow_smul_fourierOp_pow_mem_integralFormsAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any integral column phi and any natural j, N^((j+1)fa) times F^j(phi) is integral at Dn. At j=0 the diagonal comparison with S=D.piPlaces cancels Dn. In each subsequent step the source's finite Fourier calculation sends Lambda(Dn) into Lambda(Dn*d(D.nonInducedPlaces)^(-1)). The Fourier coefficients have N-adic absolute value one, and the ultrametric inequality bounds the finite sum without dividing by its cardinality. The same diagonal comparison then costs one more N^(fa).

The diagonal Schur formula, tableau-degree bounds, preservation of columns, and the Fourier reset calculation are reused from the compact GRH source through LiftCharacters. The uniform scalar estimate is a source-specific consequence. Full spanning of the projected Poincare images requires an additional argument.

## References

- Truth anchor: `D5/S3/Zeros/GRH/New/Columns/UniformFourierClearing.pow_smul_fourierOp_pow_mem_integralFormsAt`
- Truth anchor: `D5/S3/Zeros/GRH/New/Columns/UniformFourierClearing.weylGauge_pow_le_diagN`
- Dependency: [D5/S3/Zeros/GRH/New/Seesaw/LiftCharacters](../Seesaw/LiftCharacters.md)
