---
slug: singh-2026-unital-qubit-ellipsoid-optimality
bibkey: singh2026ellipsoid
doi: null
url: https://arxiv.org/abs/2606.05032
triage: theorem
motivation_gids:
  - D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.result
---

# Unital qubit weighted ellipsoid optimality

## Problem

Satvik Singh, *Gaussian mean width strong converse bound on the classical
identification capacity of quantum channels*, arXiv:2606.05032v1 (3 June 2026),
Section 4.1, equations (4.11)–(4.12), conjectures that for every unital qubit
quantum channel $\mathcal{N} : M_2(\mathbb{C}) \to M_2(\mathbb{C})$ with Bloch
singular values $s_1, s_2, s_3$ and $s_0 = 1$,

$$\inf_{\sigma \in \mathcal{D}_+(\mathbb{C}^2)} \inf_{t > 0} \log_2 \sum_{a=0}^3 s_a(\mathcal{N}, \sigma)^t = \inf_{t > 0} \log_2\left(2^{t/2} \sum_{a=0}^3 s_a^t\right) = \inf_{t > 0} \left[\frac{t}{2} + \log_2(1 + s_1^t + s_2^t + s_3^t)\right].$$

The [literature note](../Library/QuantumGeometry/singh2026ellipsoid.md) records
the source quotations and locator. Preregistration
[#30661](https://github.com/the-omega-institute/trureturing/issues/30661)
records the verbatim TeX, binding Lean definitions, and literature screen.

### Statement echo

| Source clause | Lean counterpart | Scope |
| --- | --- | --- |
| Unital CPTP qubit channel $\mathcal{N}$ | `Channel`, `IsUnital` | Arbitrary `QuantumChannel (Fin 2) (Fin 2)` fixing the identity matrix. |
| Full-rank qubit reference states $\sigma \in \mathcal{D}_+(\mathbb{C}^2)$ | `ReferenceState`, `stateMatrix` | All positive definite trace-one $2 \times 2$ states, no eigenbasis restriction. |
| Whitening congruence $\Phi_\sigma(Y) = \sigma^{-1/4} Y \sigma^{-1/4}$ | `statePower`, `phi`, `weight`, `weightedInner` | Functional-calculus real powers on the source matrix carrier. |
| Weighted singular values $s_a(\mathcal{N}, \sigma)$ | `pauliHS`, `hsMatrix`, `weightedSingular` | Sorted singular values of the Pauli-basis matrix of $\Phi_\sigma \circ \mathcal{N}$. |
| Ordinary singular values $(1, s_1, s_2, s_3)$ | `blochMatrix`, `blochSingular`, `ordinarySingular` | Literal list `![1, s_1, s_2, s_3]` from the $3 \times 3$ Bloch block. |
| Joint, mixed, scaled, and shifted infima | `log2`, `powerSum`, `stateInf`, `jointInf`, `scaledInf`, `shiftedInf` | Extended-real (`EReal`) infima over strictly positive real $t > 0$. |
| Equations (4.11)–(4.12) | `claim`, `result : claim` | Proved for every unital qubit channel, including rank-deficient channels. |

## Motivation

`D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.result` eliminates
the optimization over all full-rank qubit reference states in Proposition 4.2
of arXiv:2606.05032v1 for every unital qubit channel.

## Gap

The source establishes only the second-moment comparison ($t = 2$, equations
(4.7)–(4.10)) and leaves arbitrary real exponents $t > 0$ open. Exhaustive
absence of prior art in the literature screen of #30661 is `ASSUMED-UNVERIFIED`.

## Route

In the normalized Hermitian Pauli basis, the qubit spin-flip adjugate
$J(X) = \operatorname{Tr}(X) I - X$ has matrix $J = \operatorname{diag}(1, -1, -1, -1)$,
which is unitary and commutes with the Pauli matrix $M$ of every unital
trace-preserving qubit channel. For any full-rank qubit density state $\sigma$,
the $2 \times 2$ adjugate identity shows that the Hermitian Pauli matrix $P$ of
the quarter-power congruence $\Phi_\sigma$ obeys $P J P = c J$ with
$c = (\det \sigma)^{-1/2} \ge 2$ by AM–GM on the positive eigenvalues of
$\sigma$. Multiplying gives the direct identity

$$(P M)^\dagger (J (P M) J^\dagger) = c M^\dagger M,$$

holding for every (including rank-deficient) channel matrix $M$ without needing
invertible perturbation or continuity limits. Applying Horn weak
log-majorization (`sum_rpow_singularValues_mul_le`) at exponent $t / 2 > 0$
with unitary invariance of singular values under conjugation by $J$ gives
$c^{t/2} \sum_a s_a(M)^t \le \sum_a s_a(P M)^t$, hence
$\mathrm{powerSum}\, \mathcal{N}\, (I/2)\, t \le \mathrm{powerSum}\, \mathcal{N}\, \sigma\, t$
for every $t > 0$. Identifying the block-diagonal spectrum of $M = \operatorname{diag}(1, T)$
and taking monotonic `EReal` logarithms and infima closes all three equalities.

## Falsifier

A unital qubit channel $\mathcal{N}$ for which
$\mathrm{jointInf}\,\mathcal{N} \neq \mathrm{stateInf}\,\mathcal{N}\,(I/2)$,
$\mathrm{stateInf}\,\mathcal{N}\,(I/2) \neq \mathrm{scaledInf}\,\mathcal{N}$, or
$\mathrm{scaledInf}\,\mathcal{N} \neq \mathrm{shiftedInf}\,\mathcal{N}$
would directly refute `claim` (in particular, a full-rank state
$\sigma \in \mathcal{D}_+(\mathbb{C}^2)$ with strictly smaller infimum
$\mathrm{stateInf}\,\mathcal{N}\,\sigma < \mathrm{stateInf}\,\mathcal{N}\,(I/2)$
would refute optimality; a single-exponent pointwise violation
$\sum_a s_a(\mathcal{N}, \sigma)^t < 2^{t/2}(1 + s_1^t + s_2^t + s_3^t)$
would already refute the stronger pointwise bound `spin_weight_sum`).

## Evidence

The kernel-checked settling declaration is
`D5.S3.QuantumChannels.SinghUnitalQubitEllipsoidOptimality.result : claim`.
Its transitive axiom closure is `[Classical.choice, Quot.sound, propext]`, with
no `sorry` and no custom axioms. Its admission basis is
`open-problem-resolution (#30661; Proved)`. All 27 binding definitions and
`claim` are preserved verbatim; all supporting helpers are private and live on
the proof path of `result`. Four-slot escape registration is supplied in
`Reg/D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.lean` with
status `declared_validated`.

## Triage

| Item | Status and evidence |
| --- | --- |
| Spin-flip quarter-power reversal $P J P = c J$, $c \ge 2$ | **Kernel-checked:** private `phi_spin_phi` via $2 \times 2$ adjugate and AM–GM. |
| Direct rank-unrestricted power-sum bound for all $t > 0$ | **Kernel-checked:** private `spin_weight_sum` via $(P M)^\dagger (J P M J^\dagger) = c M^\dagger M$ and `sum_rpow_singularValues_mul_le`. |
| Block-diagonal Bloch singular-value sum | **Kernel-checked:** private `channel_singular_sum` and `sum_singular_extend`. |
| Joint, mixed, scaled, and shifted `EReal` infimum equalities | **Kernel-checked:** `result : claim`. |
| Higher-dimensional extensions ($d \ge 3$) or uniqueness of minimizer | **Open:** outside the scope of equations (4.11)–(4.12). |

### What the settlement shows

1. **Decisive mechanism (Proved: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.result`).**
   In the normalized Hermitian Pauli basis, the qubit spin-flip map
   $J(X) = \operatorname{Tr}(X) I - X$ acts as the diagonal unitary involution
   $\operatorname{diag}(1, -1, -1, -1)$ that commutes with every unital
   trace-preserving qubit channel $M$. For any full-rank qubit reference state
   $\sigma$, the $2 \times 2$ adjugate identity forces the Hermitian Pauli matrix
   $P$ of the whitening map $\Phi_\sigma$ to obey the exact reversal identity
   $P J P = c J$ with $c = (\det \sigma)^{-1/2} \ge 2$ (by AM–GM on the
   eigenvalues of $\sigma$). Consequently
   $(P M)^\dagger (J (P M) J^\dagger) = c M^\dagger M$ holds identically without
   requiring $M$ to be invertible, and Horn weak log-majorization at exponent
   $t/2 > 0$ yields the pointwise dominance
   $\mathrm{powerSum}(\mathcal{N}, I/2, t) \le \mathrm{powerSum}(\mathcal{N}, \sigma, t)$
   uniformly for every $t > 0$ and every full-rank $\sigma$.
2. **Scope and sharpness (Proved for all unital qubit channels: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.result`; higher dimensions and uniqueness: Open).**
   Because the Gram factorization never inverts $M$, the proof applies uniformly to
   all unital qubit channels, including rank-deficient and degenerate Bloch
   contractions, and attains equality at $\sigma = I/2$ for every $t > 0$ (not
   merely after taking the infimum over $t$). The adjugate reversal $P J P = c J$
   relies on $d = 2$ (where $\sigma \operatorname{adj}(\sigma) = (\det \sigma) I$
   coincides with the linear spin-flip map); extending weighted-ellipsoid optimality
   to unital channels in dimensions $d \ge 3$ and characterizing uniqueness of
   $\sigma = I/2$ remain open.
3. **Consequences for the source paper (Proved for Proposition 4.2 on unital qubit channels: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.result`; non-unital channels: Open).**
   For every unital qubit channel, Proposition 4.2 of arXiv:2606.05032v1 reduces
   unconditionally from a joint optimization over full-rank reference states
   $\sigma \in \mathcal{D}_+(\mathbb{C}^2)$ and exponents $t > 0$ to the
   one-dimensional minimization
   $\inf_{t > 0} [\frac{t}{2} + \log_2(1 + s_1^t + s_2^t + s_3^t)]$
   already evaluated at $t = 2$ in equations (4.7)–(4.10). Optimal reference states
   for non-unital qubit channels remain open.

## ASSUMED-UNVERIFIED

- Exhaustive absence of unpublished or post-screen literature settlements of
  arXiv:2606.05032v1 equations (4.11)–(4.12) beyond the literature queries
  recorded in preregistration #30661 is `ASSUMED-UNVERIFIED`.
- No mathematical assumption beyond Lean's standard three axioms
  `[Classical.choice, Quot.sound, propext]` enters `result : claim`.
