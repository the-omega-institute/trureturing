# Universal threshold absorption for the modular Ackermann map

## Abstract

The modular Ackermann map modulo two to the k has least uniform absorption threshold k minus three for depths at least three.

**Definition 1.1 (The modular Ackermann recursion).**

$$\forall N \in \mathbb{N},\; \left(\forall n \in \mathbb{N},\; \operatorname{A}\left(N, 0, n\right) = \operatorname{rem}\left(n + 1, N\right)\right) \land \left(\forall m \in \mathbb{N},\; \operatorname{A}\left(N, m + 1, 0\right) = \operatorname{A}\left(N, m, 1\right) \land \left(\forall n \in \mathbb{N},\; \operatorname{A}\left(N, m + 1, n + 1\right) = \operatorname{A}\left(N, m, \operatorname{A}\left(N, m + 1, n\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Arith/Congruence/PainAckermann.row` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Christophe Pain (2026). *Modular Ackermann maps and hierarchical structures*. DOI: [10.48550/arXiv.2603.25677](https://doi.org/10.48550/arXiv.2603.25677). URL: <https://arxiv.org/html/2603.25677v2#S2.Thmtheorem5>.

*Commentary.*

A(N, m, n) is the natural-valued map at modulus N, depth m and input n. rem(a, N) denotes the natural remainder. Definition 2.1 uses N at least two. The Lean definition is total on naturals and the conjecture uses only N at least eight.

**Theorem 1.2 (The depth-three row).**

$$\forall N \in \mathbb{N},\; \forall n \in \mathbb{N},\; \operatorname{A}\left(N, 3, n\right) = \operatorname{rem}\left(2^{n + 3} - 3, N\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Congruence/PainAckermann.row_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Christophe Pain (2026). *Modular Ackermann maps and hierarchical structures*. DOI: [10.48550/arXiv.2603.25677](https://doi.org/10.48550/arXiv.2603.25677). URL: <https://arxiv.org/html/2603.25677v2#S2.Thmtheorem5>.

*Commentary.*

The first two rows are the residues of n + 2 and 2n + 3. The third starts at the residue of five and sends its previous output r to the residue of 2r + 3.

**Theorem 1.3 (Growth below the threshold and absorption above it).**

$$\forall k \in \mathbb{N},\; \forall m \in \mathbb{N},\; \left(3 \le k \land 3 \le m\right) \Rightarrow \left(\left(\forall n \in \mathbb{N},\; n < k - 3 \Rightarrow n < \operatorname{A}\left(2^{k}, m, n\right)\right) \land \left(\forall n \in \mathbb{N},\; k - 3 \le n \Rightarrow \operatorname{A}\left(2^{k}, m, n\right) = 2^{k} - 3\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Congruence/PainAckermann.row_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Christophe Pain (2026). *Modular Ackermann maps and hierarchical structures*. DOI: [10.48550/arXiv.2603.25677](https://doi.org/10.48550/arXiv.2603.25677). URL: <https://arxiv.org/html/2603.25677v2#S2.Thmtheorem5>.

*Commentary.*

At depth three, the exponential formula gives strict growth below k minus three and the residue c = 2^k minus three at and above that threshold. Write h = k minus three. Any row f with both properties satisfies f(x) >= min(x + 1, c). Starting from one, t iterations reach at least min(t + 1, c). The next row at n is the (n + 1)-st iterate. For n >= h the n-th iterate is already at least h, so the last step yields c. For n < h, the bound at the (n + 1)-st iterate yields strict growth.

**Theorem 1.4 (The least threshold uniform in depth).**

$$\forall k \in \mathbb{N},\; \forall tau \in \mathbb{N},\; 3 \le k \Rightarrow \left(\left(\forall m \in \mathbb{N},\; 3 \le m \Rightarrow \left(\forall n \in \mathbb{N},\; \mathit{tau} \le n \Rightarrow \operatorname{A}\left(2^{k}, m, n\right) = 2^{k} - 3\right)\right) \Leftrightarrow k - 3 \le \mathit{tau}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Congruence/PainAckermann.least_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Christophe Pain (2026). *Modular Ackermann maps and hierarchical structures*. DOI: [10.48550/arXiv.2603.25677](https://doi.org/10.48550/arXiv.2603.25677). URL: <https://arxiv.org/html/2603.25677v2#S2.Thmtheorem5>.

*Commentary.*

If a natural threshold tau is below k minus three, the row at depth three and input tau has residue 2^(tau + 3) minus three, strictly below the absorption value. For k = 3 the least threshold is zero. The sharpness is for one threshold that works at every depth at least three.

**Theorem 1.5 (Pain's Conjecture 2.5).**

$$\forall k \in \mathbb{N},\; 3 \le k \Rightarrow \left(\forall m \in \mathbb{N},\; 3 \le m \Rightarrow \left(\exists tau \in \mathbb{N},\; \mathit{tau} \le k \land \left(\forall n \in \mathbb{N},\; \mathit{tau} \le n \Rightarrow \operatorname{A}\left(2^{k}, m, n\right) = 2^{k} - 3\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Congruence/PainAckermann.pain_conjecture_2_5` (`✓ std3`). ∎

*Resolves.* `Problems/pain-modular-ackermann-conjecture-2-5` (proved) by `D5/S3/Arith/Congruence/PainAckermann.pain_conjecture_2_5`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"pain-modular-ackermann-conjecture-2-5","declaration_gid":"D5/S3/Arith/Congruence/PainAckermann.pain_conjecture_2_5","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Jean-Christophe Pain (2026). *Modular Ackermann maps and hierarchical structures*. DOI: [10.48550/arXiv.2603.25677](https://doi.org/10.48550/arXiv.2603.25677). URL: <https://arxiv.org/html/2603.25677v2#S2.Thmtheorem5>.

*Commentary.*

Choose tau = k minus three at every depth. The input n ranges over all natural numbers, including values at least the modulus.

## References

- Truth anchor: `D5/S3/Arith/Congruence/PainAckermann.least_threshold`
- Truth anchor: `D5/S3/Arith/Congruence/PainAckermann.pain_conjecture_2_5`
- Truth anchor: `D5/S3/Arith/Congruence/PainAckermann.row`
- Truth anchor: `D5/S3/Arith/Congruence/PainAckermann.row_three`
- Truth anchor: `D5/S3/Arith/Congruence/PainAckermann.row_threshold`
