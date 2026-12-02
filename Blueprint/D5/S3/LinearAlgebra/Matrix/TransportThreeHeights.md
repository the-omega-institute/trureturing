# Three transport heights in shared endpoint frames

## Abstract

For three heights n=0,1,2 write Dₙ and Bₙ for the direct and two-leg proper transports. With proper endpoint frames F,G, the observation Eₙ(F,G) is the entrywise square of G⁻¹BₙF minus the entrywise square of G⁻¹DₙF, as a complete 3×3 table. The hypotheses T require (Dₙ⁻¹Bₙ)²≠I at each height, Dₙ=MₙSₙ⁻¹ and Bₙ=MₙSₙ, with Mₙ,Sₙ proper. The half-angle block Sₙ fixes the first coordinate and rotates its tangent plane with rows (cₙ,−zₙ) and (zₙ,cₙ). The unit row and nondegenerate twist imply cₙ²+zₙ²=1 and zₙ≠0. For every distinct pair i,j, writing Rᵢⱼ=Mᵢ⁻¹Mⱼ, assume every unit tangent w satisfies wᵀRᵢⱼw≠0 and Rᵢⱼw differs from both w and −w.

**Theorem 1.1 (Three individually admissible pairs can rule out a single shared mounting).**

$$T \implies \neg \exists F,G \in SO(3): \forall 0 \le n \le 2, E_{n}(F,G)=0$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/TransportThreeHeights.three_height_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If all three squared residuals vanished, each height would select a tangent input coordinate axis and an output coordinate axis on its midpoint image line. A three-frame has at most two tangent axes, since three tangent columns would make its first row zero. Two heights therefore select the same tangent input axis w. Distinct output axes would give wᵀRᵢⱼw=0. Equal output axes force Rᵢⱼw to be a signed copy of w. The hypotheses exclude all three alignments.

Take midpoints I,Q,Q², where the unit quaternion of Q is (59,2,22,0)/63, and use the same relative half-angle block (3/5,4/5) at all heights. Every two-height subset has a working shared pair of frames. The margins in |2sX|≤Y²+Z² are 248/3969 for Q and 5326520/15752961 for Q², with the same values for their inverses. The corresponding tangent quadratic forms are positive, and both relative rotations fix no unit tangent vector. Positivity also excludes a negative copy. A third sample therefore distinguishes the paths in every mounting. The kernel-checked registration constructs all three proper transports and all six ordered pair comparisons. See https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7304153492.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/TransportThreeHeights.three_height_obstruction`
- Dependency: [D5/S3/LinearAlgebra/Matrix/TransportTableSigns](TransportTableSigns.md)
