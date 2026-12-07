# The Bernoulli basin for Rule 56528

## Abstract

The Rule 56528 local-structure approximations from Bernoulli data converge for every real density in [0,1].

Fukś and Jin use the three coordinates x, y and z for the local-structure approximations to the probabilities of 00, 000 and 010. The zero density is q = 1 − p. Equation (17) uses the exact constant pq⁴ for the probability of 00100. The four remaining longer words use the Bayesian overlap products in Eq. (18). Each carries the shared pair 01 or 10, both with probability q − x. The last two words also carry 11, with probability x − 1 + 2p.

**Theorem 1.1 (Invariance and contraction of the triangle).**

$$\begin{aligned}\forall p : \mathbb{R}, \forall b : \operatorname{Blocks}, 0 < p < 1 \land \operatorname{fst}(b) - \operatorname{fst}(\operatorname{snd}(b)) = p \cdot (1 - p)^{2} \land \operatorname{Triangle}(p,\operatorname{fst}(\operatorname{coordinates}(p,b)),\operatorname{snd}(\operatorname{coordinates}(p,b))) \longrightarrow\\p \cdot (1 - p)^{2} \leq \operatorname{divisor01}(p,b) \land\\\frac{p^{2}}{1 + (1 - p)} \leq \operatorname{divisor11}(p,b) \land\\\operatorname{eq17}(p,b) = \operatorname{eq19}(p,b) \land\\\operatorname{fst}(\operatorname{eq19}(p,b)) - \operatorname{fst}(\operatorname{snd}(\operatorname{eq19}(p,b))) = p \cdot (1 - p)^{2} \land\\\operatorname{Triangle}(p,\operatorname{fst}(\operatorname{coordinates}(p,\operatorname{eq19}(p,b))),\operatorname{snd}(\operatorname{coordinates}(p,\operatorname{eq19}(p,b)))) \land\\\operatorname{energy}(p,\operatorname{fst}(\operatorname{coordinates}(p,\operatorname{eq19}(p,\operatorname{eq19}(p,b)))),\operatorname{snd}(\operatorname{coordinates}(p,\operatorname{eq19}(p,\operatorname{eq19}(p,b))))) \leq (1 - \operatorname{eta}(p)) \cdot \operatorname{energy}(p,\operatorname{fst}(\operatorname{coordinates}(p,b)),\operatorname{snd}(\operatorname{coordinates}(p,b)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/FuksJinRule56528.triangle_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Henryk Fukś, Yucen Jin (2020). *Approximating dynamics of a number-conserving cellular automaton by a finite-dimensional dynamical system*. DOI: [10.1142/S0129183120501727](https://doi.org/10.1142/S0129183120501727). URL: <https://arxiv.org/abs/2601.00479v1>.

*Commentary.*

Write r = q², A = (q − x)/p and W = (q − x − z)/p. On the plane x − y = pr, use u = A − r and d = W − r(1 − A). The triangle is u ≥ 0, d ≥ 0 and E = (1 − r)u + d ≤ p²q(2 + q). Inside it, A lies between r and M = 2q/(1 + q), while W lies between r(1 − A) and 1 − A. These intervals yield the two divisor bounds and justify cancelling the overlap products into Eq. (19).

With s = W/A, the update is A′ = A + δ and W′ = W − δ − T, where δ = r(s − 1 + r) and T = ru s²/(1 − A). The identity u′ = (u² + rd)/A gives u′ ≥ 0. The upper bound on W gives d′ ≥ [(1 − r/A)² + r²/A]d + ru²/A². The energy drops by T, which is at least r³(1 − M)u/M². Since u′ ≥ (r/M)d, two losses control the full energy with η = r⁴(1 − M)/M³.

**Theorem 1.2 (Constant endpoint orbits).**

$$\begin{aligned}(\forall n : \mathbb{N}, \operatorname{orbit}(0,n) = (1,1,0) \land \operatorname{orbit}(1,n) = (0,0,0)) \land\\\operatorname{EndpointRule}(0,(1,1,0)) \land\\\operatorname{EndpointRule}(1,(0,0,0)) \land\\\operatorname{divisor11}(0,(1,1,0)) = 0 \land\\\operatorname{divisor11}(1,(0,0,0)) = 1\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/FuksJinRule56528.endpoint_orbits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Henryk Fukś, Yucen Jin (2020). *Approximating dynamics of a number-conserving cellular automaton by a finite-dimensional dynamical system*. DOI: [10.1142/S0129183120501727](https://doi.org/10.1142/S0129183120501727). URL: <https://arxiv.org/abs/2601.00479v1>.

*Commentary.*

Both endpoint inputs have q − x = 0. The overlap denominators for 0010, 0100, 00110 and 001100 therefore vanish, and the rule in Eq. (18) assigns the value zero to all four terms. With pq⁴ = 0, Eq. (17) fixes the starting triple at either endpoint.

**Theorem 1.3 (Convergence from Bernoulli data).**

$$\begin{aligned}\forall p \in [0,1],\\\operatorname{Tendsto}(\operatorname{orbit}(p),atTop,\operatorname{nhds}(\operatorname{target}(p))) \land\\(0 < p < 1 \implies \operatorname{InteriorBasin}(p))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/FuksJinRule56528.result` (`✓ std3`). ∎

*Resolves.* `Problems/fuks-jin-rule-56528-bernoulli-basin` (proved) by `D5/S3/StatisticalMechanics/CellularAutomata/FuksJinRule56528.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"fuks-jin-rule-56528-bernoulli-basin","declaration_gid":"D5/S3/StatisticalMechanics/CellularAutomata/FuksJinRule56528.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Henryk Fukś, Yucen Jin (2020). *Approximating dynamics of a number-conserving cellular automaton by a finite-dimensional dynamical system*. DOI: [10.1142/S0129183120501727](https://doi.org/10.1142/S0129183120501727). URL: <https://arxiv.org/abs/2601.00479v1>.

*Commentary.*

The orbit starts at (q², q³, pq²) and uses the overlap recurrence, which equals Eq. (19) at every interior iterate. There u₀ = pq and d₀ = p²q, so the starting energy equals p²q(2 + q). Invariance places every subsequent triple in the same triangle and the bound 0 < η < 1 holds for the fixed density.

Combining the decrease every two steps with one-step nonincrease bounds the energy at time n by (1 − η) raised to the integer part of n/2, times the initial energy. Thus u and d tend to zero. Transforming back to the three block coordinates gives (q − pq², q − 2pq², pq⁴), the limit in Eq. (20). The endpoint orbits give the same formula at p = 0 and p = 1.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/FuksJinRule56528.endpoint_orbits`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/FuksJinRule56528.result`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/FuksJinRule56528.triangle_step`
