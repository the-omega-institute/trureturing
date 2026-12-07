# Chardine's three-halves bound

## Abstract

Witnessed up-steps in a finite sign walk are at most three halves of its descents.

**Definition 1.1 (Unit steps).**

$$\forall u \in \mathbb{N} \to \mathbb{Z},\; \forall N \in \mathbb{N},\; (\operatorname{Walk}\left(u, N\right)) \Leftrightarrow (\forall i \in \mathbb{N},\; (i < N) \Rightarrow ((u\left(i + 1\right) = u\left(i\right) + 1) \lor (u\left(i + 1\right) = u\left(i\right) - 1)))$$

*Formalization.* `D5/S3/Combinatorics/Games/ChardineThreeHalves.Walk` (`✓ std3`).

*Citation.* Clément Chardine (2026). *Recamán's sequence at high altitude*. DOI: [10.48550/arXiv.2612.03291](https://doi.org/10.48550/arXiv.2612.03291). URL: <https://arxiv.org/abs/2612.03291v1>.

*Commentary.*

Each of the first N increments is +1 or −1. The initial height is any integer.

**Definition 1.2 (Relative-area witness).**

$$\forall u \in \mathbb{N} \to \mathbb{Z},\; \forall s \in \mathbb{N},\; \forall t \in \mathbb{N},\; (\operatorname{Wit}\left(u, s, t\right)) \Leftrightarrow ((u\left(t\right) = u\left(s\right) + 1) \land (\sum_{s \le i < t} (u\left(i\right) - u\left(s\right)) = -1))$$

*Formalization.* `D5/S3/Combinatorics/Games/ChardineThreeHalves.Wit` (`✓ std3`).

*Citation.* Clément Chardine (2026). *Recamán's sequence at high altitude*. DOI: [10.48550/arXiv.2612.03291](https://doi.org/10.48550/arXiv.2612.03291). URL: <https://arxiv.org/abs/2612.03291v1>.

*Commentary.*

Definition 3.1 uses the half-open window starting at the source and ending before the target. The predicate is used only for strictly earlier sources in the witnessed-rise count.

**Definition 1.3 (Witnessed rises).**

$$\forall u \in \mathbb{N} \to \mathbb{Z},\; \forall N \in \mathbb{N},\; \operatorname{W}\left(u, N\right) = \left|\{t:\mathbb{N} \mid (t < N) \land ((u\left(t + 1\right) = u\left(t\right) + 1) \land (\exists s \in \mathbb{N},\; (s < t) \land (\operatorname{Wit}\left(u, s, t\right))))\}\right|$$

*Formalization.* `D5/S3/Combinatorics/Games/ChardineThreeHalves.W` (`✓ std3`).

*Citation.* Clément Chardine (2026). *Recamán's sequence at high altitude*. DOI: [10.48550/arXiv.2612.03291](https://doi.org/10.48550/arXiv.2612.03291). URL: <https://arxiv.org/abs/2612.03291v1>.

*Commentary.*

Each rising target time counts once if it has an earlier source with relative area −1.

**Definition 1.4 (Descents).**

$$\forall u \in \mathbb{N} \to \mathbb{Z},\; \forall N \in \mathbb{N},\; \operatorname{D}\left(u, N\right) = \left|\{t:\mathbb{N} \mid (t < N) \land (u\left(t + 1\right) = u\left(t\right) - 1)\}\right|$$

*Formalization.* `D5/S3/Combinatorics/Games/ChardineThreeHalves.D` (`✓ std3`).

*Citation.* Clément Chardine (2026). *Recamán's sequence at high altitude*. DOI: [10.48550/arXiv.2612.03291](https://doi.org/10.48550/arXiv.2612.03291). URL: <https://arxiv.org/abs/2612.03291v1>.

*Commentary.*

Each falling step among the first N steps counts once.

**Theorem 1.5 (The three-halves bound).**

$$\forall u \in \mathbb{N} \to \mathbb{Z},\; \forall N \in \mathbb{N},\; (\operatorname{Walk}\left(u, N\right)) \Rightarrow (2 \cdot \operatorname{W}\left(u, N\right) \le 3 \cdot \operatorname{D}\left(u, N\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Games/ChardineThreeHalves.result` (`✓ std3`). ∎

*Resolves.* `Problems/chardine-2026-problem-9-2` (proved) by `D5/S3/Combinatorics/Games/ChardineThreeHalves.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chardine-2026-problem-9-2","declaration_gid":"D5/S3/Combinatorics/Games/ChardineThreeHalves.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Clément Chardine (2026). *Recamán's sequence at high altitude*. DOI: [10.48550/arXiv.2612.03291](https://doi.org/10.48550/arXiv.2612.03291). URL: <https://arxiv.org/abs/2612.03291v1>.

*Commentary.*

Charge a witnessed rise from height q to the last earlier descent from q+1 if it exists. Otherwise its witness contains a descent from q−1 and the rise is the first from q. For a height r with one descent and a charge of the second kind, the competing rises from r+1 force three descents from r+1 per charge of the first kind, strictly before the sole descent from r. Compare their relative areas at the first and last targets and at their corresponding sources. A descending pass allocates one unit per height with both charges on its sole descent. At each level the number of units that cannot be retained is at most one. It goes two levels down if that level lacks the two charges on a sole descent, and one level down otherwise, where the collision estimate guarantees at least three descents. Conservation of the two pending arrival counts gives the bound on the sum of the charges.

## References

- Truth anchor: `D5/S3/Combinatorics/Games/ChardineThreeHalves.D`
- Truth anchor: `D5/S3/Combinatorics/Games/ChardineThreeHalves.W`
- Truth anchor: `D5/S3/Combinatorics/Games/ChardineThreeHalves.Walk`
- Truth anchor: `D5/S3/Combinatorics/Games/ChardineThreeHalves.Wit`
- Truth anchor: `D5/S3/Combinatorics/Games/ChardineThreeHalves.result`
