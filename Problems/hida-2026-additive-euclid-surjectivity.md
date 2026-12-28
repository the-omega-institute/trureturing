---
slug: hida-2026-additive-euclid-surjectivity
bibkey: hida2026additive
doi: 10.5281/zenodo.24474166
url: https://math.colgate.edu/~integers/aag5/aag5.pdf
triage: theorem
motivation_gids:
  - D5/S1/Depth/ContinuedFractions/GaussInverseStep.gauss_inverse_step_recovers_quotient
---

# Surjectivity of Hida's infinite additive Euclid coding

## Problem

Hida asks in [§4, p. 19](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=19):

> Is every weakly increasing sequence of positive integers realizable as the associated infinite sequence for some $(x_1,x_2)\in X_R\setminus E$?

Here $X_R$ has $0\le x_2\le x_1<1$ and $E$ consists of positions from
which every play terminates. See the [Library note](../Library/Analysis/hida2026additive.md).

## Motivation

Like ordinary continued-fraction coding, this game assigns integer digits
to a real orbit. Ordinary Gauss quotient recovery inverts a floor step
by choosing a reciprocal branch. Hida's step instead uses a ceiling
allowance and must keep two ordered positive coordinates after each
grouped move. The question tests which sequences survive that constraint.
[Frozen Gauss quotient recovery](../D5/S1/Depth/ContinuedFractions/GaussInverseStep.lean)
supplies the floor-step analogy. The refutation uses the additive recurrence.

## Gap

The proof of Theorem 3 shows that infinite codes are positive and weakly
increasing. Surjectivity asks whether these conditions suffice.
The [tier-1 preregistration](https://github.com/the-omega-institute/trureturing/issues/47795)
records the pre-probe literature screen and the exact affirmative claim.

## Route

With indices shifted down by one, the affirmative statement is
`D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.claim`.
Its orbit witness satisfies
`D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.Realizes`.

| Source requirement | Lean counterpart in `claim` and `Realizes` |
| --- | --- |
| Infinite sequence of positive integers | `a : ℕ → ℕ` and `∀ i : ℕ, 0 < a i` |
| Weak increase | `Monotone a` |
| An initial position in the real domain with nonzero second coordinate | `x : ℕ → ℝ` with `0 < x 1`, `x 1 ≤ x 0`, and `x 0 < 1` |
| Infinite orbit | For every `i : ℕ`, `0 < x (i + 2)` and `x (i + 2) < x (i + 1)` |
| The grouped update | `x (i + 2) = x i + (a i : ℝ) * x (i + 1) - 1` |
| The associated digit | `⌈(1 - x i) / x (i + 1)⌉ = (a i : ℤ)` |

Each partial move uses a positive integer portion of the remaining
allowance, decreasing it by that amount. Every play reaches the same
next pair once the allowance has been exhausted. Theorem 3's proof
identifies membership in $E$ with reaching a zero remainder for
nonterminal positions. Thus the positive infinite orbit models exactly
the coding on $X_R\setminus E$. The initial inequality is weak so that
equal coordinates are included. At every step the denominator is
positive. By the recurrence the strict remainder bounds are equivalent
to $a_i-1<(1-x_i)/x_{i+1}<a_i$. This gives the required ceiling.

Take every digit to be one. Let $\delta=1-x_0>0$. The initial order and
strict remainder decrease give $x_i\le x_0$. The recurrence therefore
gives $x_{i+2}\le x_{i+1}-\delta$. Induction gives
$x_{n+1}\le x_1-n\delta$. By the Archimedean property take
$n>x_1/\delta$ to contradict positivity.

## Falsifier

A positive infinite additive Euclid orbit coding the all-ones sequence
would defeat this obstruction. Equal initial coordinates and the digit
one are both allowed. A zero remainder ends the orbit.

## Evidence

The [independent review](https://github.com/the-omega-institute/trureturing/issues/47795#issuecomment-8150142379)
checks the grouped coding against the source and verifies the all-ones
obstruction. The Lean endpoint is
`D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.result`,
the literal negation of the complete affirmative claim. The compiled report
confirms the closed negation and measures the axiom closure as
`Classical.choice`, `Quot.sound`, and `propext`.

The frozen module statement pin is
`sha256:7c8795bbee03017dbcf249551f8b072d840b9c19e4415a4764cfbfae28a6ebc5`.

| Declaration | Compiled statement ID |
| --- | --- |
| `Realizes` | `sha256:6b215221ccca52da3f3865ed360890ec6ce775e78f2ae4a67251f05ae4ba809e` |
| `claim` | `sha256:b86cf1759015439efbf567f88ec84e44257f7dd560eba1e7ca38f94797989e64` |
| `result` | `sha256:2bea481c8482e5b220bb661bcf90b738d834bd388400a29010a2c482cb702e9d` |

[Lean source](../D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.lean) ·
[Blueprint](../Blueprint/D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.md) ·
[Frozen state](../Golden/Frozen/state/D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.lean.json)

The current verified bytes are Lean `71c4bb62f9b6e64f296d247654a7affe130f83cd6337b8f78c72f167f534b666`,
Scribe `e036cbcb161c5ee5cafa1dabc80f8a3850f025c7ae52806e772942927125415d`,
Blueprint `f641b6075ffbea8eacb32f2bc035fcc16eed509aa691b55c16ff88c2e8ba1a99`,
and Library `bbda6b0802cafb1d5d9da08da9df464fd9d33a7cb20dcf4c78241780a65a7a94`.
The selected Hida-plus-Gauss scoped report is
`a5693082a09fc0e94c016dfff14401bf849fdbe4ca027447ef80ea50b4ffcd7b`.

## Triage

Tier 1, `theorem`. The constant-one counterexample refutes the exact
surjectivity claim. The designated `result` has `proof_shape: content`
and `admission_basis: open-problem-resolution`. Its `escape_witness` is
the inductive bound $x_{n+1}\le x_1-n\delta$, used with the Archimedean
choice of $n$ to contradict positivity. The proof has zero direct
frozen dependencies. The designated refutation result qualifies for
the Reg exemption under SPEC A5.6.

### What the settlement shows

The fixed positive drop excludes the smallest allowed code. The
independent review gives a further informal necessity argument. A
bounded nondecreasing code would eventually be constant at some
$m\ge1$. On that tail the positive differences $d_i=x_i-x_{i+1}$
satisfy $d_{i+2}-d_{i+1}=d_i+(m-1)d_{i+1}\ge0$. The positive
differences are then eventually bounded below by a positive constant,
which again contradicts positivity of the remainders. This
unboundedness argument is outside the Lean endpoint. Hida's forward
monotonicity result still applies. The earlier review left sufficiency of
unbounded codes and injectivity open. The separate injectivity refutation
is recorded in [#47799](https://github.com/the-omega-institute/trureturing/issues/47799).

## ASSUMED-UNVERIFIED

The bounded literature screen does not establish historical priority.
The equivalence between the grouped recurrence and the original game
is justified by the move rule and Theorem 3's proof. The Lean endpoint
uses the recurrence representation.
