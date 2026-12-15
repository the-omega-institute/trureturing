# An upper bound for the balanced double-star Ramsey ratio

## Abstract

The balanced three-color double-star threshold and its limiting ratio have upper bounds.

**Theorem 1.1 (The finite threshold).**

$$\forall a \in \mathbb{N},\; 1 \le a \Rightarrow R\left(a\right) \le \left\lfloor\frac{5 \cdot a}{2}\right\rfloor + 2$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyUpperBound.ramsey_le_five_halves` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

For each positive natural a, every three-coloring at order floor(5a/2)+2 contains an ordinary D(a,a) with a common omitted color. Write s for the host order minus one and k for s−2a. In an avoiding coloring an omitted-color degree above 2a forces every neighbor in that graph to have degree at most a. Low-degree sets of different omitted colors are disjoint. Two colors with high vertices would require more low vertices than the host contains. At a low vertex, the omitted degrees sum to 2s > 5a, so some other color must have a high vertex there. Applying this observation to a neighbor of that high vertex forces a second high color. Thus every omitted degree lies between a+1 and 2a. Each eligible ordered center pair then has at least k common neighbors in the original color, by the available-leaf union condition. Counting from a fixed endpoint bounds each original color degree below by s/4. The three degrees sum to s, so each is at most s/2 and their squares sum to at most 3s²/8. Over the whole host the ordered pairs demand at least 2nsk same-color two-step walks. The upper count by middle vertices includes coincident endpoints and is at most 3ns²/8. Since k ≥ s/5, the bounds contradict each other.

**Theorem 1.2 (The bound on the limiting ratio).**

$$\operatorname{sup}\left(\{\frac{((R\left((m - 1 : \mathbb{N})\right) - 1 : \mathbb{N}) : \mathbb{R})}{(m : \mathbb{R})} \mid m \in \mathbb{N}, 2 \le m\}\right) \le \frac{(5 : \mathbb{R})}{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyUpperBound.ramsey_ratio_sup_le_five_halves` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

For every natural m at least two, set a = m−1 in the finite bound. Subtract one in the naturals, then coerce to the reals and divide by m. Each resulting ratio is at most 5/2, so their real supremum is at most 5/2. The convergence theorem identifies this supremum with the limit in Problem 9.2, whose exact value remains open. The Reg readout for this theorem still lacks a source binding certificate for the shifted ratio. [Reg source binding gap](https://github.com/the-omega-institute/trureturing/issues/44353#issuecomment-7718447128).

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyUpperBound.ramsey_le_five_halves`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyUpperBound.ramsey_ratio_sup_le_five_halves`
- Dependency: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit](RamseyLimit.md)
