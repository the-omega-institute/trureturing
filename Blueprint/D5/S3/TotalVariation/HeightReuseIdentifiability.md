# Which partial height-reuse experiments identify the mask law?

## Abstract

Can the law of observed agreement bits identify an unknown distribution of reuse masks? At one gate, the answer depends on the difference between the reuse and refresh responses. Observing several gates requires a separate condition for every group of gates.

Let I be a finite set of gates and Z a finite set of latent states with real weights w(z). A mask M⊆I switches gate i from response xᵢ(z) to yᵢ(z) when i∈M. All weights and responses may be real for the determinant identity. For each S⊆I and M⊆I, K(S,M) is the weighted sum over z of the product of the selected responses over i∈S. Use the same subset coordinates on both axes. Define Δ_S as the weighted sum over z of ∏ᵢ∈S(yᵢ(z)−xᵢ(z)). In particular Δ_∅ equals the total latent weight.

**Theorem 1.1 (Factorization of the mask moment determinant).**

$$\operatorname{det}(K) = \prod_{S \subseteq I} \Delta_{S}$$

*Proof.* Machine-checked in Lean as `D5/S3/TotalVariation/HeightReuseIdentifiability.mask_moment_determinant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write a selected response as the refresh response plus the contrast multiplied by the indicator of reuse. Expanding the product on S indexes terms by T⊆S. The coefficient of T is the weighted average of the contrast product on T times the refresh-response product on S∖T. A term contributes to column M exactly when T⊆M. Consequently K factors into a subset-lower coefficient matrix and the inclusion matrix with entries 1 for T⊆M. Ordering subsets by cardinality makes both factors triangular. Their diagonal entries are respectively Δ_S and one.

Let P be the probability simplex on all masks. A vector p in P has nonnegative entries summing to one. With normalized latent weights the empty row of K consists of ones. For a probability experiment take nonnegative latent weights, sign means in [−1,1], and gate signs independent conditional on the latent state and mask. The Kp entries are then the joint Walsh moments. A full binary agreement table is equivalent to these moments by finite Walsh inversion.

**Theorem 1.2 (A criterion on the probability simplex).**

$$(\forall p,q \in P, Kp = Kq \Rightarrow p=q) \iff \forall S \subseteq I, \Delta_{S} \neq 0$$

*Proof.* Machine-checked in Lean as `D5/S3/TotalVariation/HeightReuseIdentifiability.mask_moment_identifiability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume ∑z w(z)=1. The determinant criterion gives injectivity of K on all real mask weights precisely when every Δ_S is nonzero. To see why restricting to P has the same criterion, take signed vectors u,v with Ku=Kv. Reading the empty row shows they have equal total mass. Add the same offset 1+|u_M|+|v_M| to both at each mask M, then divide both resulting positive vectors by their common total. This preserves equality of the readings and places the vectors in P. Injectivity there implies u=v.

In the two-height experiment set z=(h,k), xᵢ=aᵢ(h)bᵢ(k) and yᵢ=aᵢ(h)². For a two-gate example, draw h,k independently and uniformly from {1,2}; both families have gate mean 1 at their own index and 0 elsewhere. Each one-gate agreement sign then has mean 1/4 under refresh and 1/2 under reuse. Both singleton contrasts equal 1/4. The joint contrast is zero because the two first gate means never have simultaneous support. The mixture giving equal mass to the empty and full masks and the mixture giving equal mass to the two singleton masks therefore have identical observations. In the order (−,−),(−,+),(+,−),(+,+), both give masses 1/16,1/4,1/4,7/16. Here + means agreement.

For six prime gates at a finite list of zero ordinates, aᵢ(h)=bᵢ(h)=cos(h log pᵢ). With independent uniform draws of the ordinates counting multiplicity and an independent mask, the criterion uses one contrast average for each of the 64 subsets. Numerical inverse gains at selected octaves are reported with their separate conditioning calculations at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7305927615.

## References

- Truth anchor: `D5/S3/TotalVariation/HeightReuseIdentifiability.mask_moment_determinant`
- Truth anchor: `D5/S3/TotalVariation/HeightReuseIdentifiability.mask_moment_identifiability`
