# The fourth-power cyclic deficit

## Abstract

A finite lower bound for the fourth-power deficit of cyclic binary words.

**Theorem 1.1 (Budget exclusion for closed walks).**

$$\forall s : \operatorname{Fin}\left(16\right), (\forall xs : \operatorname{List}\left(\mathbb{B}\right), (\operatorname{word}\left(\operatorname{run}\left(\operatorname{start}\left(s\right), xs\right)\right) = s \Rightarrow \left(11 \le \operatorname{len}\left(\operatorname{run}\left(\operatorname{start}\left(s\right), xs\right)\right) \Rightarrow \left(5 \le \operatorname{zeros}\left(\operatorname{run}\left(\operatorname{start}\left(s\right), xs\right)\right) \Rightarrow \left(5 \le \operatorname{ones}\left(\operatorname{run}\left(\operatorname{start}\left(s\right), xs\right)\right) \Rightarrow \left(2 \le \operatorname{rises}\left(\operatorname{run}\left(\operatorname{start}\left(s\right), xs\right)\right) \Rightarrow \left(\neg \operatorname{cost}\left(\operatorname{run}\left(\operatorname{start}\left(s\right), xs\right)\right) \le 10\right)\right)\right)\right)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthCertificate.closedWalk_not_cost_le_ten` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The register stores four preceding bits. An appended one pays one unit for every zero in the register. The search caps the length, zero, one and rise counters at eleven, five, five and two. A verified return-cost potential prunes branches above budget ten. The rank decreases whenever the capped state changes within budget, so the finite search covers walks of arbitrary length. The private theorem certificate checks all sixteen seeds with fuel forty-eight. The fourth-power classification uses this checked instance through the cyclic-word budget exclusion.

**Definition 1.2 (Charge at a cyclic position).**

$$\forall n : \mathbb{N}, (\forall w : \operatorname{Fin}\left(n + 1\right) \to \mathbb{B}, (\forall i : \operatorname{Fin}\left(n + 1\right), (\operatorname{cyclicCharge}\left(w, i\right) = \sum_{j=1}^{4} \operatorname{toNat}\left((w(i) \land \neg w(i - j))\right))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthCertificate.cyclicCharge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The formula displays the positive-length specialization used by the theorem. A position colored one pays one unit for each of the preceding four positions colored zero. A position colored zero pays zero.

**Theorem 1.3 (Budget exclusion for cyclic words).**

$$\forall n : \mathbb{N}, (\forall w : \operatorname{Fin}\left(n + 1\right) \to \mathbb{B}, (11 \le n + 1 \Rightarrow \left(5 \le \sum_{i\in \operatorname{Fin}\left(n + 1\right)} \operatorname{toNat}\left(\neg w(i)\right) \Rightarrow \left(5 \le \sum_{i\in \operatorname{Fin}\left(n + 1\right)} \operatorname{toNat}\left(w(i)\right) \Rightarrow \left(2 \le \sum_{i\in \operatorname{Fin}\left(n + 1\right)} \operatorname{toNat}\left((w(i) \land \neg w(i - 1))\right) \Rightarrow \left(\neg \sum_{i\in \operatorname{Fin}\left(n + 1\right)} \operatorname{cyclicCharge}\left(w, i\right) \le 10\right)\right)\right)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthCertificate.cyclic_not_charge_le_ten` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Seeding the register with the four bits preceding index zero makes a full period into a closed walk. The counters record the length, the two color counts, the number of zero-to-one transitions and the sum of the cyclic charges.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthCertificate.closedWalk_not_cost_le_ten`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthCertificate.cyclicCharge`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthCertificate.cyclic_not_charge_le_ten`
