# A parity obstruction on the six-bit cube

## Abstract

Near a half-turn resonance, when can the six-bit parity table gain a thirty-sixth match?

A preparation p predicts the sum of a common circle offset and one increment for each active bit. Its target is zero at even weights and x turns at odd weights. A(p) counts residuals of circle norm at most r. Fold the target into the positive arc near zero. A preparation Q(x,r) uses six increments x/3 and common origin −x. Set T(x)=x/3.

**Theorem 1.1 (The sharp noise radius on a closed phase arc).**

$$\forall p, L(A,p) \land M(A,p) \land C(A,p)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/HalfTurnParityAntichains.half_turn_noise_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The implication L(A,p) concerns 0 ≤ x ≤ 3/22. If A(p)≥36 then r≥T(x), and if r≥T(x) then A(Q(x,r))≥36. The adjacent implication M(A,p) states that 3/22 ≤ x and r < (1−4x)/10 give A(p) ≤ 35. In particular r < 1/50 suffices throughout [3/22,1/5]. For any real x and r, C(A,p) states that A(p) ≤ 35 whenever 6r < ‖2x‖ and 10r < ‖4x‖, where the norm measures distance to the nearest integer. More than half of the 64 words include a pair differing only in each chosen coordinate. The two targets on this edge have opposite parity, so the measured increment is within 2r of either x or −x on the circle. Flip every negative-sign bit to put all six ideal increments in the positive direction. A flip can exchange the roles of the two parity classes globally and preserves equality of parity.

Consider two distinct comparable retained words of the same parity after these flips. First suppose their Hamming separation h is 2 or 4. Subtracting their equal target phases leaves the ideal phase hx with norm at most 2(h+1)r: each of the h increment errors costs at most 2r, and the two endpoint residuals together cost at most 2r. If r<x/3 and x≤3/22, both hx and 1−hx exceed 2(h+1)r for h=2 and h=4. On [3/22,1/5] the two chord norms are 2x and 1−4x. Their radius bounds meet at x=3/22, and (1−4x)/10 is the smaller bound thereafter. On [1/5,1/4] the same formulas continue, and beyond one quarter the linear bound selects only negative radii, which retain no words. Other integer translates are farther away. This contradicts retention of the pair.

Comparable odd ranks differ by at most four, so the retained odd sets form an antichain. For the even sets the only additional possible inclusion runs from the empty word to the full word. If the empty word is retained, no intermediate even rank can be retained and the even count is at most two. Otherwise the even sets also form an antichain. In the permutation-chain bound each retained word of weight j contributes 1/binomial(6,j). The largest even coefficient is 15 and the largest odd coefficient is 20, so at most 35 words remain. At the threshold, words of weights 2, 4 and 5 have residuals −x/3, x/3 and −x/3 for Q(x,r). Their counts 15, 15 and 6 attain the required 36. Translating each increment and the target by one half preserves every address residual because its weight minus its parity is even. Negating all phases also preserves its norm. These symmetries give the interpretation of the folded arc around zero and one half.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/HalfTurnParityAntichains.half_turn_noise_threshold`
- Dependency: [D5/S3/Observer/Conditioning/NoisyCubeIntegerAgreement](NoisyCubeIntegerAgreement.md)
