---
slug: hida-2026-additive-euclid-injectivity
bibkey: hida2026additive
doi: 10.5281/zenodo.24474166
url: https://math.colgate.edu/~integers/aag5/aag5.pdf
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.Realizes
---

# Injectivity of Hida's infinite additive Euclid coding

## Problem

Takanori Hida, *An Additive Variant of the Game Euclid*, *Integers* **26**
(2026), G5, §4, p. 19, asks the following about the correspondence from
$(x_1,x_2)\in X_R\setminus E$ to its weakly increasing infinite sequence
of positive integers. [Published question](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=19) · [Library note](../Library/Analysis/hida2026additive.md)

> Is this correspondence one-to-one?

The journal PDF and the PDF archived under the version DOI were verified
byte for byte. The edition SHA-256 is
`c2c31ad9e4ab8ff643cfd529bbc4fcb6f7cc66b142cdcb3393513f787a60a5cb`.
[Version DOI](https://doi.org/10.5281/zenodo.24474166)

Two ordered starts with first coordinates $3/8$ and $1/2$ share the
same code $4,16,64,\ldots$, refuting injectivity.

## Motivation

Hida's grouped step determines a digit from each current pair. Injectivity
asks whether that information recovers the initial pair when the entire
infinite code is given. The two starts in this example agree at every
digit of the infinite sequence.

## Gap

The proof of Theorem 3 constructs the forward coding and shows that the
digits of an infinite orbit are weakly increasing. The tier-1
preregistration records two bounded source and repository screens. They
found no exact earlier answer within their scope and identified a
different recurrence in the related continued-fraction literature.
[Theorem 3 proof, pp. 14–17](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=14) · [Preregistration #47799](https://github.com/the-omega-institute/trureturing/issues/47799) · [Library search log](../Library/Analysis/hida2026additive.md#source-search-log)

## Route

For a nonterminal pair $(u,v)$ with $0<v\le u<1$, put
$a=\lceil(1-u)/v\rceil$. Before reduction modulo one, after unwrapped
moves of cumulative multiplier $s<a$, the current pair is $(u+sv,v)$.
The next ceiling is $a-s$, so a smaller legal multiplier increases $s$
and leaves the first coordinate below one. Using the full remaining
allowance makes the cumulative multiplier $a$. Reduction modulo one
subtracts one, and sorting gives $(v,u+av-1)$ since $0\le u+av-1<v$.
Every play reaches that grouped pair within $a$ moves. A zero second
coordinate ends play. Thus the starts in $X_R\setminus E$ are exactly
those with a positive second coordinate throughout the grouped orbit,
including at the start.
[Real domain and Theorem 3 proof, pp. 13–15](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=13)

Lean indexes from zero, where Hida starts from one. The affirmative
`claim` uses the shared orbit predicate
`D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.Realizes`.
[Definition of `Realizes`](../D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.lean#L18)

| Source requirement | Lean counterpart |
| --- | --- |
| One weakly increasing infinite code of positive integers | `a : ℕ → ℕ`, `∀ i : ℕ, 0 < a i`, and `Monotone a` |
| Two starts in $X_R\setminus E$, including starts on the diagonal | `x y : ℕ → ℝ`, with `Realizes a x` and `Realizes a y`. For either orbit, `Realizes` requires `0 < x 1`, `x 1 ≤ x 0`, `x 0 < 1`, and `0 < x (i + 2) ∧ x (i + 2) < x (i + 1)` for every `i`. |
| Each grouped step has its prescribed digit | `x (i + 2) = x i + (a i : ℝ) * x (i + 1) - 1` and `⌈(1 - x i) / x (i + 1)⌉ = (a i : ℤ)` for every `i`, in both orbits. |
| Injectivity | `(x 0, x 1) = (y 0, y 1)` |

Take $a_i=4^{i+1}$ for $i\ge0$. Fix $b\in[3/8,1/2]$ and use the
complete space of sequences in $[0,1/2]$ with the uniform distance.
Define $(T_b u)_0=b$ and $(T_b u)_{i+1}=(1-u_i+u_{i+2})/a_i$.
The numerator lies in $[1/2,3/2]$ and $a_i\ge4$, so $T_b$ maps the
space to itself. The difference in each updated coordinate has magnitude
at most $2\lVert u-v\rVert_\infty/a_i$. Thus the contraction constant
is at most $1/2$, and the fixed-point theorem gives an orbit $x$ with
$x_0=b$.

At the fixed point, $1/2\le a_ix_{i+1}\le3/2$. Since $a_{i+1}=4a_i$,
we have $0<x_{i+2}\le3/(8a_i)<1/(2a_i)\le x_{i+1}$.
The initial pair satisfies $0<x_1\le3/8\le b<1$. Rearranging the
fixed-point equation gives the grouped recurrence. Dividing by the
positive $x_{i+1}$ gives
$a_i-1<(1-x_i)/x_{i+1}<a_i$, so the integer ceiling is $a_i$ at
every index. Taking $b=3/8$ and $b=1/2$ gives two realizing orbits.
Equality of their ordered starts would imply equality of these first
coordinates.

## Falsifier

The construction would fail if either witness left the real starting
domain, reached a zero remainder, or had a grouped ceiling different
from $4^{i+1}$ at any index. For this counterexample, it suffices to
check the different first coordinates once both infinite codes agree.

## Evidence

The registered result is
`D5/S0/Certificates/Games/HidaAdditiveEuclidInjectivityRefutation.result`.
The scoped Lean report confirms that it is the
closed negation of `claim`. Both declarations and the private orbit
construction `exists_orbit` have exactly the three allowed axioms
`Classical.choice`, `Quot.sound`, and `propext`. The same three are the
union of axioms across the module's 23 report rows.
[Lean result](../D5/S0/Certificates/Games/HidaAdditiveEuclidInjectivityRefutation.lean#L167) · [Formal evidence](https://github.com/the-omega-institute/trureturing/issues/47799#issuecomment-8165196562) · [Public answer on #47799](https://github.com/the-omega-institute/trureturing/issues/47799#issuecomment-8150559605)

The report's source SHA-256 matches the local Lean file,
`2c8d92e21411fa03a59b6d931417a7e4e25c7fd4ca0a758691dbc5b1b6652db9`.
The scoped report SHA-256 is
`4030f35d3fe5f7c96fbca7d92cd34730de6f0d4421368c114ae1b8a485530d83`.
The injectivity module's frozen statement pin is
`sha256:81d3abbf2bb01fd01d379ef1990343cb64e515e10327c7c475b652e304d1baa3`.
[Injectivity frozen state](../Golden/Frozen/state/D5/S0/Certificates/Games/HidaAdditiveEuclidInjectivityRefutation.lean.json) · [Surjectivity frozen state](../Golden/Frozen/state/D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.lean.json)

| Declaration | Compiled statement ID |
| --- | --- |
| `claim` | `sha256:517bbf489ebbee3f32be9fb5b8630d7114422945128dfffddf4256b0bf999386` |
| `result` | `sha256:36867442eefa5832a9e0b752d8abc09304bdc4bb74c4e6823f0f1464d6cbfdef` |
| Direct frozen dependency `HidaAdditiveEuclidSurjectivityRefutation.Realizes` | `sha256:6b215221ccca52da3f3865ed360890ec6ce775e78f2ae4a67251f05ae4ba809e` |

## Triage

Tier 1, `theorem`. The endpoint refutes the affirmative statement. The
proof shape is `content` under `open-problem-resolution`. The
`escape_witness` is the fixed-point construction with a freely chosen
first coordinate and the bounds that make its remainder positive and
strictly decreasing at every step. The designated refutation result
qualifies for the Reg exemption under SPEC A5.6.

## ASSUMED-UNVERIFIED

Forward-citation coverage was incomplete because of rate limits and
indexing gaps. Historical priority remains undetermined. The grouped
step's correspondence with legal plays comes from the move rule and the
proof of Theorem 3. The compiled endpoint works with `Realizes`.
[Library search log](../Library/Analysis/hida2026additive.md#source-search-log)
