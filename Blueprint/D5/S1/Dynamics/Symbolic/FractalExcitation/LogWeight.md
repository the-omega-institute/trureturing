# Exponential flipped-bit growth in Remark 2.11

## Abstract

Every fractal generator admits an excitation family whose log flipped-bit weight has order r.

Perković and Placke, arXiv:2612.00406v1, Remark 2.11, write ‘Numerically, we observe that there always exists a choice of excitation for which the number of flipped bits in Eᵣ grows exponentially with r.’

**Theorem 1.1 (The constructed family for each witness grows exponentially).**

$$\operatorname{log}(\operatorname{wt}(\operatorname{E}(r))) = \operatorname{Theta}(r)$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/FractalExcitation/LogWeight.log_weight_isTheta_of_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Domagoj Perković and Benedikt Placke (2026). *On the Structure of Translation-Invariant, Linear Constraint Models in Two Dimensions*. URL: <https://arxiv.org/pdf/2612.00406v1>.

*Commentary.*

For a fixed witness the eventual lower bound is 2ʳ/(4a) and the upper bound is wt(p)tʳ with t ≥ 2. Taking logs and absorbing the fixed additive terms gives positive lower and upper linear bounds in r.

**Theorem 1.2 (Every fractal generator admits the claimed excitation).**

$$\begin{aligned}\exists e , E , \neg ( e \in \operatorname{im}(H) )\\\land ( \forall r , \operatorname{H}(\operatorname{E}(r)) = f^{2^{r}} \cdot e )\\\land \operatorname{log}(\operatorname{wt}(\operatorname{E}(r))) = \operatorname{Theta}(r)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/FractalExcitation/LogWeight.remark_2_11_log_weight` (`✓ std3`). ∎

*Resolves.* `Problems/perkovic-placke-2026-remark-2-11` (proved) by `D5/S1/Dynamics/Symbolic/FractalExcitation/LogWeight.remark_2_11_log_weight`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"perkovic-placke-2026-remark-2-11","declaration_gid":"D5/S1/Dynamics/Symbolic/FractalExcitation/LogWeight.remark_2_11_log_weight","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Domagoj Perković and Benedikt Placke (2026). *On the Structure of Translation-Invariant, Linear Constraint Models in Two Dimensions*. URL: <https://arxiv.org/pdf/2612.00406v1>.

*Commentary.*

Choose p and e from Definition 2.4 and use the Appendix C family Eᵣ = f^(2ʳ−1) • p. The result includes the complete Laurent-polynomial syndrome identity at every r and the asymptotic statement about labelled flip counts.

## References

- Truth anchor: `D5/S1/Dynamics/Symbolic/FractalExcitation/LogWeight.log_weight_isTheta_of_witness`
- Truth anchor: `D5/S1/Dynamics/Symbolic/FractalExcitation/LogWeight.remark_2_11_log_weight`
- Dependency: [D5/S1/Dynamics/Symbolic/FractalExcitation/WeightBounds](WeightBounds.md)
