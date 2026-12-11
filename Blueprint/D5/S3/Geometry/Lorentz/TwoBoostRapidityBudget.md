# Total rapidity for two planar boosts

## Abstract

The exact joint phase image and the least sum of input rapidities for two planar boosts.

Use the orientation and phase of Quantum Geometry §17.3. For a target z, write x = Re z and y = Im z. The phase modulus is cosh of half the resultant rapidity and the phase argument is half the signed Wigner rotation. The input budget counts full rapidities.

**Theorem 1.1 (Exact and bounded sum).**

$$0 \le s \Rightarrow \left(\left(\left(\exists a \in \mathbb{R},\; \exists b \in \mathbb{R},\; \exists theta \in \mathbb{R},\; 0 \le a \land \left(0 \le b \land \left(a + b = s \land \operatorname{phasePoint}\left(a, b, theta\right) = z\right)\right)\right) \Leftrightarrow \left(1 \le x \land \left(x \le \operatorname{cosh}\left(\frac{s}{2}\right) \land y^{2} \le \left(x - 1\right) \cdot \left(\operatorname{cosh}\left(\frac{s}{2}\right) - x\right)\right)\right)\right) \land \left(\left(\exists a \in \mathbb{R},\; \exists b \in \mathbb{R},\; \exists theta \in \mathbb{R},\; 0 \le a \land \left(0 \le b \land \left(a + b \le s \land \operatorname{phasePoint}\left(a, b, theta\right) = z\right)\right)\right) \Leftrightarrow \left(1 \le x \land \left(x \le \operatorname{cosh}\left(\frac{s}{2}\right) \land y^{2} \le \left(x - 1\right) \cdot \left(\operatorname{cosh}\left(\frac{s}{2}\right) - x\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/TwoBoostRapidityBudget.phase_disk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonnegative budget s, set C = cosh(s/2). Both images fill the closed disk with diameter [1,C]. For a given split the hyperbolic addition and subtraction formulas give endpoints D = cosh((a − b)/2) and C. The circle equation is y² = (x − D)(C − x). The disk inequality bounds the recovered D below by one, so the arcosh split realizes the point by the joint circle criterion. At the right tip the split (s,0) suffices. The disk inequality is monotone in C, which gives the bounded-sum image.

**Theorem 1.2 (Inverse unordered split).**

$$\left(a + b = s \land \left(1 \le x \land \left(x < \operatorname{cosh}\left(\frac{s}{2}\right) \land y^{2} \le \left(x - 1\right) \cdot \left(\operatorname{cosh}\left(\frac{s}{2}\right) - x\right)\right)\right)\right) \Rightarrow \left(\left(\exists theta \in \mathbb{R},\; \operatorname{phasePoint}\left(a, b, theta\right) = z\right) \Leftrightarrow \left(\left(a = \frac{s + 2 \cdot \operatorname{arcosh}\left(x - \frac{y^{2}}{\operatorname{cosh}\left(\frac{s}{2}\right) - x}\right)}{2} \land b = \frac{s - 2 \cdot \operatorname{arcosh}\left(x - \frac{y^{2}}{\operatorname{cosh}\left(\frac{s}{2}\right) - x}\right)}{2}\right) \lor \left(b = \frac{s + 2 \cdot \operatorname{arcosh}\left(x - \frac{y^{2}}{\operatorname{cosh}\left(\frac{s}{2}\right) - x}\right)}{2} \land a = \frac{s - 2 \cdot \operatorname{arcosh}\left(x - \frac{y^{2}}{\operatorname{cosh}\left(\frac{s}{2}\right) - x}\right)}{2}\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/TwoBoostRapidityBudget.inverse_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At x < C, division by C − x fixes the inner endpoint D and arcosh recovers the unsigned difference d. The two orders of the split produce the same phase circle. For nonnegative inputs this point has positive circle radius, so the joint circle criterion fixes the relative direction modulo a full turn. In particular z = 1 with s > 0 gives equal inputs and the opposing direction.

**Theorem 1.3 (All directions at the right tip).**

$$\operatorname{phasePoint}\left(a, b, theta\right) = \operatorname{cosh}\left(\frac{a + b}{2}\right) \Leftrightarrow \left(a = 0 \lor \left(b = 0 \lor \operatorname{cos}\left(theta\right) = 1\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/TwoBoostRapidityBudget.right_tip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every nonnegative split reaches C at aligned axes. Each zero input allows every direction, including the collapsed disk s = 0. For a pair of nonzero inputs, reaching the tip requires cosine one.

**Theorem 1.4 (Exact attainable sums and minimum).**

$$\left(\exists a \in \mathbb{R},\; \exists b \in \mathbb{R},\; \exists theta \in \mathbb{R},\; 0 \le a \land \left(0 \le b \land \left(a + b = s \land \operatorname{phasePoint}\left(a, b, theta\right) = z\right)\right)\right) \Leftrightarrow \left(\left(z = 1 \land 0 \le s\right) \lor \left(1 < x \land 2 \cdot \operatorname{arcosh}\left(x + \frac{y^{2}}{x - 1}\right) \le s\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/TwoBoostRapidityBudget.attainable_sums` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identity phase has minimum zero. At x > 1, rearrange the disk inequality to C ≥ x + y²/(x − 1), then use monotonicity of cosh on nonnegative half-rapidities. Every sum at or above the resulting threshold is attained. A phase with x = 1 and nonzero imaginary part is excluded, as is every phase with x < 1.

**Theorem 1.5 (Equality at the minimum).**

$$\left(1 < x \land a + b = 2 \cdot \operatorname{arcosh}\left(x + \frac{y^{2}}{x - 1}\right)\right) \Rightarrow \left(\left(\left(y \ne 0 \land \operatorname{phasePoint}\left(a, b, theta\right) = z\right) \Rightarrow a = b\right) \land \left(y = 0 \Rightarrow \left(\operatorname{phasePoint}\left(a, b, theta\right) = z \Leftrightarrow \left(a = 0 \lor \left(b = 0 \lor \operatorname{cos}\left(theta\right) = 1\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/TwoBoostRapidityBudget.minimizing_splits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At x > 1 with y nonzero, the minimum puts the target on the disk boundary away from the right tip. Comparing the circle and disk equalities forces D = 1 and hence equal inputs. At a real x > 1 the target is the right tip of its minimum disk. Every split attains it with aligned axes, and a zero input removes the direction constraint.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/TwoBoostRapidityBudget.attainable_sums`
- Truth anchor: `D5/S3/Geometry/Lorentz/TwoBoostRapidityBudget.inverse_split`
- Truth anchor: `D5/S3/Geometry/Lorentz/TwoBoostRapidityBudget.minimizing_splits`
- Truth anchor: `D5/S3/Geometry/Lorentz/TwoBoostRapidityBudget.phase_disk`
- Truth anchor: `D5/S3/Geometry/Lorentz/TwoBoostRapidityBudget.right_tip`
- Dependency: [D5/S3/Geometry/Lorentz/TwoBoostWigner](TwoBoostWigner.md)
