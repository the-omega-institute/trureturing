# The plus-block mass after the Pell last pinch

## Abstract

Trace weights and one-sided purity bounds control the normalized plus-block mass after squaring and its square.

**Theorem 1.1 (Upper bounds for the normalized plus-block mass and its square).**

$$\forall x0 \in \mathrm{Real},\; \forall x1 \in \mathrm{Real},\; \forall x2 \in \mathrm{Real},\; \forall x3 \in \mathrm{Real},\; 0 \le \mathit{x0} \Rightarrow \left(\mathit{x0} < 1 \Rightarrow \left(\mathit{x1} \le 1 \Rightarrow \left(0 \le \mathit{x2} \Rightarrow \left(\mathit{x2} \le 1 \Rightarrow \left(\frac{1}{2} \le \mathit{x3} \Rightarrow \left(\frac{\frac{1 + \mathit{x0} \cdot \mathit{x1}}{2}^{2} \cdot \mathit{x2}}{\frac{1 + \mathit{x0} \cdot \mathit{x1}}{2}^{2} \cdot \mathit{x2} + \frac{1 - \mathit{x0} \cdot \mathit{x1}}{2}^{2} \cdot \mathit{x3}} \le \frac{2 \cdot \left(1 + \mathit{x0} \cdot \mathit{x1}\right)^{2}}{2 \cdot \left(1 + \mathit{x0} \cdot \mathit{x1}\right)^{2} + \left(1 - \mathit{x0} \cdot \mathit{x1}\right)^{2}} \land \frac{\frac{1 + \mathit{x0} \cdot \mathit{x1}}{2}^{2} \cdot \mathit{x2}}{\frac{1 + \mathit{x0} \cdot \mathit{x1}}{2}^{2} \cdot \mathit{x2} + \frac{1 - \mathit{x0} \cdot \mathit{x1}}{2}^{2} \cdot \mathit{x3}}^{2} \le \frac{2 \cdot \left(1 + \mathit{x0} \cdot \mathit{x1}\right)^{2}}{2 \cdot \left(1 + \mathit{x0} \cdot \mathit{x1}\right)^{2} + \left(1 - \mathit{x0} \cdot \mathit{x1}\right)^{2}}^{2}\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/PellPlusBlockMass.plusBlockMassAfterSquare_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the row 1 or row 2 last pinch, c is retention and z is the retained coefficient used in the trace weights (1 ± cz)/2. Assume 0 ≤ c < 1, z ≤ 1, plus purity in [0,1], and minus purity at least 1/2. Multiply each squared trace weight by its respective purity. The normalized plus mass is the plus term divided by the sum of the two terms. It is at most 2(1 + cz)² / [2(1 + cz)² + (1 − cz)²], and its square is at most the square of that bound. The two inequalities supply the mass cap in Quantum Geometry, Appendix J.5, once the block trace weights and purity bounds have been established.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/PellPlusBlockMass.plusBlockMassAfterSquare_bounds`
