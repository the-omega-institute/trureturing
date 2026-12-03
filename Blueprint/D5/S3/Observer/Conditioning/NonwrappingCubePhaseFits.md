# Lifting a majority of circle matches to integer matches

## Abstract

When do arbitrary phase increments improve agreement with a two-level target on a Boolean cube?

Fix a binary role table on the full n-bit cube and a contrast z on the additive real circle. The target at address x is its role digit times z. A trial t predicts a common circle offset plus the increments of the bits selected by x. Write A(t) for its number of exact matches. Write H(z) when kz=0 and |k|≤n+1 imply k=0. For integer offset c and integer slopes e, I(c,e) counts exact integer matches to the role digits. The trial T(c,e) installs cz and the increments eᵢz on the same target. Let E(e) say that each integer slope has absolute value at most one.

**Theorem 1.1 (Ternary integer slopes attain the best phase agreement).**

$$\forall t, H(z) \implies (\exists c,e, E(e) \land A(t) \le I(c,e)) \land (\forall c,e, I(c,e) \le A(T(c,e)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/NonwrappingCubePhaseFits.integer_phase_fit_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If at most half the addresses match, a constant majority role achieves at least that score. Above half, flip one bit to pair off all addresses. Each direction has an edge with both endpoints matched. Its phase increment is the difference between two role digits times z, so it has an integer slope in {−1,0,1}.

Pick any matched reference address y. Its digit minus the sum of its integer slopes gives an offset c. At another matched address x, subtract the reference equation. Every differing bit contributes at most one to the absolute difference of the slope sums. Subtracting the role difference adds at most one more. The resulting integer has absolute value at most n+1 and annihilates z. By H(z) it vanishes as an integer, so x remains a match. Conversely, multiplying any exact integer fit equation by z gives the corresponding circle equality.

In six bits the ternary slopes give 729 possibilities. For a fixed slope vector, the best offset is a most frequent value among the 64 differences between a target digit and the corresponding sum of slopes. The hypothesis holds for infinite-order contrast and for finite order greater than seven. https://github.com/the-omega-institute/trureturing-books/issues/6171#issuecomment-7359386214

## References

- Truth anchor: `D5/S3/Observer/Conditioning/NonwrappingCubePhaseFits.integer_phase_fit_comparison`
