# Agreement laws under partial height reuse

## Abstract

A comparison can refresh the sampling height at some gates and reuse it at others. Given the two heights, each gate tosses its own pair of sign coins. Once the heights are hidden, agreement outcomes at different gates can be dependent. Their joint distribution can be calculated directly from the gate means.

Let I be a finite set of gates, H and K finite sets of heights, and M⊆I the gates that reuse their height. Assign real weights w(h), v(k) and real gate means aᵢ(h), bᵢ(k). The pair (h,k) has product weight w(h)v(k). At a fixed pair, gate i draws its first sign with mean aᵢ(h). The second sign uses mean aᵢ(h) again on M and bᵢ(k) elsewhere. A sign s∈{−1,1} with mean x has mass (1+sx)/2. Multiply all conditional sign-coin masses and sum over the heights and sign pairs yielding the agreement word o to obtain P_M(o). These finite sums are polynomial identities for arbitrary real inputs. Nonnegative weights of total mass one on each height space and gate means in [−1,1] give their probability interpretation.

For a subset S⊆I put A=S∩M and B=S∖M. Write c_S(h)=∏ᵢ∈S aᵢ(h), d_S(k)=∏ᵢ∈S bᵢ(k), and X_S(o) for the product of the observed signs on S, assigning +1 to agreement and −1 to disagreement. The empty product is one. All displayed identities hold for each choice of the finite sets, weights, means and reuse mask.

**Theorem 1.1 (How the reuse mask enters a joint moment).**

$$\forall S \subseteq I, \sum_{o} X_{S}(o)P_{M}(o) = (\sum_{h} \operatorname{w}\left(h\right) c_{S}(h) c_{A}(h)) (\sum_{k} \operatorname{v}\left(k\right) d_{B}(k))$$

*Proof.* Machine-checked in Lean as `D5/S3/TotalVariation/SharedHeightAgreement.agreement_walsh_moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The agreement sign is the product of the two sign coins. Conditional independence therefore gives its mean as the product of their means. Summing at every gate outside S gives one. Inside S, the first height contributes c_S(h) from the first coins and c_A(h) from the reused second coins. The refreshed second coins contribute d_B(k). Summing with product weight separates the two height averages.

Consider two gates, an empty reuse mask and independent uniform heights h,k∈{−1,1}. Set a₁(h)=a₂(h)=h and b₁(k)=b₂(k)=k. Both agreement signs equal hk. Each gate agrees with probability one half, but the two gates agree together with probability one half and their joint sign moment is one. Multiplying the marginal agreement probabilities would give one quarter.

**Theorem 1.2 (Reconstruction of every agreement word).**

$$\forall o, 2^{\lvert I\rvert} P_{M}(o) = \sum_{S \subseteq I} X_{S}(o) (\sum_{h} \operatorname{w}\left(h\right) c_{S}(h) c_{A}(h)) (\sum_{k} \operatorname{v}\left(k\right) d_{B}(k))$$

*Proof.* Machine-checked in Lean as `D5/S3/TotalVariation/SharedHeightAgreement.agreement_cell_reconstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For words o,u the sum of X_S(o)X_S(u) over all S is the product over i of one plus the product of their signs at i. Equal words give 2 to the power |I|. Distinct words have a differing coordinate whose factor vanishes. This isolates P_M(o) in the inverse Walsh sum.

In the six-prime comparison, take I={2,3,5,7,11,13}, let h and k range independently over the same finite list of ordinates in one octave, and give each occurrence uniform weight. Both gate families have mean cos(h log p) at ordinate h. A fixed mask gives one 64-cell column by this formula. If the mask is random and independent of the heights, mixing these columns with its probabilities gives the observation law. The experimental protocol and interval calculations are recorded at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7305927615.

## References

- Truth anchor: `D5/S3/TotalVariation/SharedHeightAgreement.agreement_cell_reconstruction`
- Truth anchor: `D5/S3/TotalVariation/SharedHeightAgreement.agreement_walsh_moments`
