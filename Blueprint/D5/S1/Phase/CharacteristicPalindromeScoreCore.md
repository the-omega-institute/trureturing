# Characteristic Palindrome Score Estimates

## Abstract

Bounds for a finite cosine score formed from convergent denominators.

**Definition 1.1 (Unwrapped orbit position).**

$$\forall(\alpha:\mathbb{R})(n:\mathbb{N}),\operatorname{orbitPosition}(\alpha,n)=(n+1)\alpha$$

*Formalization.* `D5/S1/Phase/CharacteristicPalindromeScoreCore.orbitPosition` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The index starts with one turn increment of α.

**Definition 1.2 (Orbit phase).**

$$\forall(\alpha:\mathbb{R})(n:\mathbb{N}),\operatorname{phase}(\alpha,n)=\operatorname{Int}.\operatorname{fract}(\operatorname{orbitPosition}(\alpha,n))$$

*Formalization.* `D5/S1/Phase/CharacteristicPalindromeScoreCore.phase` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The fractional part takes values in the half-open unit interval.

**Definition 1.3 (Cosine in turns).**

$$\forall(x:\mathbb{R}),\operatorname{turnCos}(x)=\operatorname{cos}(2\pi x)$$

*Formalization.* `D5/S1/Phase/CharacteristicPalindromeScoreCore.turnCos` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

One unit of the argument corresponds to one full period.

**Definition 1.4 (Cosine at a selected frequency).**

$$\forall(q:\mathbb{N})(x:\mathbb{R}),\operatorname{wave}(q,x)=\operatorname{turnCos}(q x)$$

*Formalization.* `D5/S1/Phase/CharacteristicPalindromeScoreCore.wave` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The natural frequency multiplies the phase before the cosine.

**Definition 1.5 (Finite endpoint score).**

$$\forall(\alpha:\mathbb{R})(q:\mathbb{N}\to\mathbb{N})(m n:\mathbb{N}),\operatorname{score}(\alpha,q,m,n)=\sum_{5\leq k\leq m}[\operatorname{wave}(q(k),\operatorname{phase}(\alpha,0))-\operatorname{wave}(q(k),\operatorname{phase}(\alpha,n))]$$

*Formalization.* `D5/S1/Phase/CharacteristicPalindromeScoreCore.score` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sum is empty for cutoffs below five.

**Definition 1.6 (Convergent error).**

$$\forall(\alpha:\mathbb{R})(p:\mathbb{N}\to\mathbb{Z})(q:\mathbb{N}\to\mathbb{N})(k:\mathbb{N}),\operatorname{error}(\alpha,p,q,k)=\lvert q(k)\alpha-p(k)\rvert$$

*Formalization.* `D5/S1/Phase/CharacteristicPalindromeScoreCore.error` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The numerator and denominator are read at the same index.

**Definition 1.7 (Convergent hypotheses).**

$$\forall(\alpha:\mathbb{R})(p:\mathbb{N}\to\mathbb{Z})(q:\mathbb{N}\to\mathbb{N}),\operatorname{ConvergentBounds}(\alpha,p,q)\iff[q(0)=1\land\operatorname{Monotone}(q)\land(\forall(k:\mathbb{N}),2q(k)\leq q(k+2))\land13\leq q(6)\land(\forall(k:\mathbb{N}),\operatorname{error}(\alpha,p,q,k)\leq1/q(k+1))\land(\forall(k:\mathbb{N}),1/(q(k)+q(k+1))\leq\operatorname{error}(\alpha,p,q,k))]$$

*Formalization.* `D5/S1/Phase/CharacteristicPalindromeScoreCore.ConvergentBounds` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The structure pairs three growth conditions and a starting value with upper and lower error estimates.

**Theorem 1.8 (Positive denominators).**

$$\forall(\alpha:\mathbb{R})(p:\mathbb{N}\to\mathbb{Z})(q:\mathbb{N}\to\mathbb{N}),\operatorname{ConvergentBounds}(\alpha,p,q)\longrightarrow(\forall(k:\mathbb{N}),0<q(k))$$

*Proof.* Machine-checked in Lean as `D5/S1/Phase/CharacteristicPalindromeScoreCore.pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Monotonicity and the zeroth denominator give positivity at every index.

**Theorem 1.9 (A convergent cutoff for each positive length).**

$$\forall(\alpha:\mathbb{R})(p:\mathbb{N}\to\mathbb{Z})(q:\mathbb{N}\to\mathbb{N}),\operatorname{ConvergentBounds}(\alpha,p,q)\longrightarrow(\forall(L:\mathbb{N}),0<L\longrightarrow\exists(r:\mathbb{N}),q(r)\leq L\land L<q(r+1))$$

*Proof.* Machine-checked in Lean as `D5/S1/Phase/CharacteristicPalindromeScoreCore.cutoff_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two-step doubling produces a denominator above the length. A first crossing supplies the adjacent indices.

**Theorem 1.10 (Terminal cosine sum).**

$$\forall(x:\mathbb{R})(p:\mathbb{Z})(N:\mathbb{N}),\lvert x-p\rvert\leq1/2\longrightarrow2\leq N\lvert x-p\rvert\longrightarrow\lvert\sum_{0\leq t<N}\operatorname{turnCos}([t+2]x)\rvert\leq N/4$$

*Proof.* Machine-checked in Lean as `D5/S1/Phase/CharacteristicPalindromeScoreCore.abs_terminal_cos_sum_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The geometric-sum numerator is at most two in modulus. The lower bound on the denominator uses the distance to the specified integer p.

**Theorem 1.11 (Mean endpoint score).**

$$\forall(\alpha:\mathbb{R})(p:\mathbb{N}\to\mathbb{Z})(q:\mathbb{N}\to\mathbb{N}),\operatorname{ConvergentBounds}(\alpha,p,q)\longrightarrow(\forall(m:\mathbb{N}),5\leq m\longrightarrow(m-4)/2\leq\frac{\sum_{0\leq t<4q(m+1)}\operatorname{score}(\alpha,q,m,t+1)}{4q(m+1)})$$

*Proof.* Machine-checked in Lean as `D5/S1/Phase/CharacteristicPalindromeScoreCore.score_mean_ge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Average over the positive endpoints through four times the next denominator.

**Theorem 1.12 (Initial endpoint score).**

$$\forall(\alpha:\mathbb{R})(q:\mathbb{N}\to\mathbb{N})(m:\mathbb{N}),\operatorname{score}(\alpha,q,m,0)=0$$

*Proof.* Machine-checked in Lean as `D5/S1/Phase/CharacteristicPalindromeScoreCore.score_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each summand subtracts the same wave value at the initial endpoint.

**Theorem 1.13 (Score difference along one interval).**

$$\forall(\alpha:\mathbb{R})(p:\mathbb{N}\to\mathbb{Z})(q:\mathbb{N}\to\mathbb{N}),\operatorname{ConvergentBounds}(\alpha,p,q)\longrightarrow(\forall(i j r m:\mathbb{N}),i<j\longrightarrow j-i<q(r+1)\longrightarrow\lvert\operatorname{phase}(\alpha,i)-(1-\operatorname{phase}(\alpha,j))\rvert\leq3/q(r)\longrightarrow\lvert\operatorname{score}(\alpha,q,m,j)-\operatorname{score}(\alpha,q,m,i)\rvert\leq32\pi)$$

*Proof.* Machine-checked in Lean as `D5/S1/Phase/CharacteristicPalindromeScoreCore.score_edge_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At and below the cutoff, cosine symmetry and the comparison phase bound control the score difference. Above the cutoff, the convergent error bounds its change along the orbit. Two-step denominator growth makes both sums geometric and gives the 32π bound.

**Theorem 1.14 (A large score at a finite endpoint).**

$$\forall(\alpha:\mathbb{R})(p:\mathbb{N}\to\mathbb{Z})(q:\mathbb{N}\to\mathbb{N}),\operatorname{ConvergentBounds}(\alpha,p,q)\longrightarrow(\forall(m:\mathbb{N}),5\leq m\longrightarrow\exists(n:\mathbb{N}),1\leq n\land n\leq4q(m+1)\land(m-4)/2\leq\operatorname{score}(\alpha,q,m,n))$$

*Proof.* Machine-checked in Lean as `D5/S1/Phase/CharacteristicPalindromeScoreCore.exists_score_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each denominator contributing to the score, the first phase contributes at least three quarters and the terminal phases contribute at most one quarter on average. The latter estimate sums a geometric progression of rotations. Some endpoint among the first four times the (m + 1)-st denominator attains the resulting lower bound.

## References

- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScoreCore.ConvergentBounds`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScoreCore.abs_terminal_cos_sum_le`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScoreCore.cutoff_exists`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScoreCore.error`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScoreCore.exists_score_witness`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScoreCore.orbitPosition`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScoreCore.phase`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScoreCore.pos`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScoreCore.score`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScoreCore.score_edge_le`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScoreCore.score_mean_ge`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScoreCore.score_zero`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScoreCore.turnCos`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeScoreCore.wave`
