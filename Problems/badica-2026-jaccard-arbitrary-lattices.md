---
slug: badica-2026-jaccard-arbitrary-lattices
bibkey: badica2026jaccardlattices
doi: 10.48550/arXiv.2608.18194
url: https://arxiv.org/abs/2608.18194v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Lattices/BadicaJaccardArbitraryLattices.result
---

# Bădică–Bădică: the Jaccard triangle inequality on arbitrary lattices

## Problem

C. Bădică and A. Bădică, *On the Triangle Inequality for the Jaccard Distance in Arbitrary Lattices*, arXiv:2608.18194v1, Section 8, asks whether the generalized Jaccard distance

$$d_{f,J}(A,B)=1-\frac{f(A\wedge B)}{f(A\vee B)}$$

satisfies the triangle inequality on arbitrary lattices under either of two sets of hypotheses: strict positivity, monotonicity, supermodularity and log-submodularity of $f$; or strict positivity, monotonicity and supermodularity of both $f$ and $1/f$. These are the second and fourth questions, preregistered in [#20617](https://github.com/the-omega-institute/trureturing/issues/20617).

### Statement echo

| source clause | Lean counterpart |
| --- | --- |
| Arbitrary lattice, without distributivity or relative complementation | Universe-polymorphic $L$ with only a `Lattice L` instance in `claim` and `claimSufficiency` |
| Strict positivity | `IsStrictlyPositive`: $\forall X,\ 0<f(X)$ |
| Monotonicity | Mathlib `Monotone f` |
| Supermodularity | `IsSupermodular`: $f(X)+f(Y)\le f(X\vee Y)+f(X\wedge Y)$ |
| Submodularity and log-submodularity | `IsSubmodular` is the reversed sum inequality; `IsLogSubmodular` is strict positivity conjoined with submodularity of $\log\circ f$ |
| Equation (17) | `jaccardDist` is the literal real-valued meet-over-join quotient above |
| Second question | `claim`, proved by `result` |
| Fourth question, with Theorem 4's positivity and monotonicity | `claimSufficiency`, proved by `resultSufficiency` |

The definitions preserve the preregistered source expressions literally. The repeated strict-positivity hypothesis inside log-submodularity is part of that convention. The generic Mathlib `IsStrictlyPositive` has a corresponding pointwise specialization; its use does not replace the binding source definition.

## Motivation

Theorem 2 assumes a relatively complemented distributive lattice. Both formal statements remove those structural restrictions for the triangle inequality. Theorem 4 states necessary conditions on an arbitrary lattice; the fourth question asks whether they suffice.

## Gap

For the second and fourth questions on Eq. (17), separation of points and a full `MetricSpace` instance lie outside the formal result. The necessity direction of Theorem 4 is literature-attested. The [item 3 result](#section-8-item-3-symmetric-difference) treats the separate symmetric-difference formula.

The literature screen recorded in #20617 found no settlement among the arXiv versions, citing-work searches and named formal-conjecture catalogs it checked. OpenAlex and Semantic Scholar citation queries returned HTTP 429. Literature completeness is `ASSUMED-UNVERIFIED`.

## Route

Put $b=f(B)$, $x=f(A\wedge B)$, $y=f(B\wedge C)$, $z=f(A\wedge C)$, $w=f(A\vee C)$, $p=1/f(A\vee B)$ and $q=1/f(B\vee C)$. Monotonicity and the two supermodularity assumptions give

$$x,y\le b,\qquad p,q\le 1/b,\qquad x+y\le b+z,\qquad p+q\le 1/b+1/w.$$

The triangle inequality reduces to $xp+yq\le 1+z/w$. Interchanging the two terms permits $q\le p$. If $b\le z$, then

$$xp+yq\le b(p+q)\le 1+b/w\le 1+z/w.$$

If $z\le b$, then

$$xp+yq=x(p-q)+(x+y)q\le (b-z)p+z(p+q)\le 1+z/w.$$

This proves `resultSufficiency`. For the second question, write $r=f(X)$, $s=f(Y)$, $m=f(X\vee Y)$ and $t=f(X\wedge Y)$. Supermodularity gives $r+s\le m+t$; log-submodularity and positivity give $mt\le rs$. Thus

$$r^{-1}+s^{-1}=\frac{r+s}{rs}\le\frac{m+t}{rs}\le\frac{m+t}{mt}=m^{-1}+t^{-1}.$$

The reciprocal is supermodular, so `result` follows. All helper proofs use order comparisons, case distinctions and algebraic normalization; their classification is bind-only under the open-problem-resolution admission basis.

## Falsifier

A counterexample would be a lattice, a strictly positive monotone valuation satisfying one of the two exact hypothesis sets, and a triple violating the triangle inequality. The formal theorems quantify over every such triple. The numerical checks test only the finite scopes specified below and provide no universal proof.

## Evidence

The source module is `D5/S3/Combinatorics/Lattices/BadicaJaccardArbitraryLattices.lean`. Its public theorems are `D5.S3.Combinatorics.Lattices.BadicaJaccardArbitraryLattices.resultSufficiency` and `D5.S3.Combinatorics.Lattices.BadicaJaccardArbitraryLattices.result`. The unique `OpenProblemResolutionClaim` marks `result` as Proved. The toolchain is `leanprover/lean4:v4.35.0` and pinned Mathlib revision is `56a005855ea17e0b0958f73ec801ae140b0a1679`. Both statements have the admission basis `open-problem-resolution (#20617; Proved)`, generality I and utility none.

The escape audit is unfinished for both public theorems: [#21649](https://github.com/the-omega-institute/trureturing/issues/21649). A dependent source arena, faithful reconstruction and equivalence bridge, whole-family variation, sensitivity and observational-dependence evidence remain uncompiled. No Reg mirror or validated registration is asserted.

The consistency check is in [the experiments repository, pinned directory](https://github.com/the-omega-institute/trureturing-experiments/tree/2cfc99876ed22f8f3e4e64efdfb58443745f9091/docs/reports/badica-2026-jaccard-arbitrary-lattices), file `check.py`, SHA-256 `d68ad0712f308c730d0bbb76af6ce2482776e6eba0e448f779e92ec0d147cbb9`. The command `git -C /Users/auric/trureturing-experiments show 2cfc99876ed22f8f3e4e64efdfb58443745f9091:docs/reports/badica-2026-jaccard-arbitrary-lattices/check.py | /opt/homebrew/bin/python3 -` exits 0. It checks every triple on the Boolean lattice $2^3$ for $f(S)=|S|+1$; samples 200,000 positive valuations on each of $N_5$ and $M_3$ for Theorem 4; and samples 400,000 valuations on each lattice for the log-submodular claim. Exactly 1,059 and 1,279 valuations pass the respective triangle tests, with zero failures of the necessary conditions; exactly 1,041 and 977 valuations satisfy the claim's hypotheses, with zero triangle violations. Its role is consistency and source fidelity. The Lean proof establishes the unbounded statements.

### Section 8 item 3 symmetric difference

The paper asks whether the Section 5 symmetric-difference metric extends to arbitrary lattices when the original structural assumptions are dropped. Theorem 3 proves the triangle inequality for sectionally complemented distributive lattices and positive, monotone, submodular valuations vanishing at bottom. A strict reverse triangle in a sectionally complemented nondistributive lattice refutes the metric extension. [Published question](https://arxiv.org/html/2608.18194v1#S8.I1.i3) · [Theorem 3](https://arxiv.org/html/2608.18194v1#Thmtheorem3)

The stronger existential-choice claim of [item 3](badica-2026-jaccard-arbitrary-lattices-item-3.md) ranges over bounded lattices in Lean's `Type`, with sectional complementation and a monotone submodular $f:L\to\mathbb R$. It requires $f$ to be nonnegative, strictly positive away from bottom, and zero at bottom. If there exists a valid upper-bound-independent complement assignment, the claim asks for a valid assignment under which every triangle holds. Each assignment supplies $B'_U$ for all $B\le U$, with $B'_U\le U$, $B\wedge B'_U=\bot$ and $B\vee B'_U=U$. Sectional complementation asserts the corresponding existence in every $[\bot,U]$. For $A\vee B\le U$, Eq. (41) is
$$A\setminus_U B=A\wedge B'_U,\qquad A\Delta_U B=(A\setminus_U B)\vee(B\setminus_U A).$$
Upper-bound independence equates each ordered difference for any two allowed $U$. The subscript $U$ makes the ambient bound explicit. Lean uses $\sqcup$ and $\sqcap$ for the same join and meet and allows separate bounds on the three edges. Independence gives the common-bound formulation as well. [Issue #43787](https://github.com/the-omega-institute/trureturing/issues/43787) · [Eqs. (38) and (41)](https://arxiv.org/html/2608.18194v1#S5.E38)

Equation (42) returns $0$ at $(\bot,\bot)$ and otherwise returns the real quotient $f(A\Delta_U B)/f(A\vee B)$. Positivity off bottom gives a positive denominator in the second branch. Lean uses decidable equality for the bottom test, available classically on each carrier. The top assumption restricts the tested class as preregistered and is satisfied by the witness. [Eq. (42)](https://arxiv.org/html/2608.18194v1#S5.E42)

The witness is the six-element lattice with bottom, top and four incomparable atoms. The values at bottom, the atoms and top are $0$, $4,5,6,7$ and $8$, respectively. This valuation is strictly monotone. For distinct atoms the sum of their values is at least $4+5=9$, exceeding the join-plus-meet value $8+0=8$. For comparable pairs the submodular inequality is an equality. Pairing the atoms of values $4,5$ and $6,7$ supplies an admissible involution in the top interval. For any admissible assignment the difference is independent of the upper bound. If one operand is bottom or the operands are equal, the meet and join laws determine that difference. Otherwise the operands are distinct nonbottom elements whose join is top, forcing the bound.

An admissible assignment is determined by its fixed-point-free atom map in the top interval. The four independent choices of one of three other atoms give $3^4=81$ maps, including non-involutive and non-injective maps. For distinct atoms the numerator is the value of the chosen target if exactly one chooses the other, $8$ if both do, and $0$ if neither does. The finite Lean certificate finds a strict reverse triangle for every map on three distinct atoms. The common positive denominator $8$ transfers each comparison to Eq. (42) in $\mathbb R$. This proves `BadicaSymmetricDifferenceRefutation.result : ¬ claim`. [Blueprint](../Blueprint/D5/S3/Combinatorics/Lattices/BadicaSymmetricDifferenceRefutation.md) · [Library source](../Library/FiniteGeometry/badica2026jaccardlattices.md)

## Triage

| item | status | evidence kind and scope |
| --- | --- | --- |
| Second Section 8 question | proved | Kernel-checked `result`, with the exact `claim` telescope |
| Fourth Section 8 question | proved | Kernel-checked `resultSufficiency`, with the exact `claimSufficiency` telescope |
| Decisive mechanism: two supermodularity applications and monotonicity through $B$ | proved | Proved in prose in Route; implemented in `resultSufficiency` and its private scalar helpers |
| Arbitrary-lattice scope without complements or distributivity | proved | Kernel-checked public statements require only `Lattice L` |
| Characterization with Theorem 4 | proved | Proved in prose: the literature-attested necessity direction and kernel-checked sufficiency give equivalence for strictly positive valuations; necessity is not kernel-checked here |
| Symmetric-difference formula under submodular valuations | refuted | One six-element lattice defeats every valid complement assignment for Eq. (42) |
| Separation and full metric structure | open | Neither public theorem asserts separation or a `MetricSpace` instance |
| Boolean, $N_5$ and $M_3$ fidelity checks | computed | Pinned experiment and exact counts in Evidence; finite samples only |
| Uniform extension of the experiment | open | No inference from the samples; the two universal triangle claims instead have kernel proofs |
| Host-resource and process-safety scope | computed | Scoped verification uses serialized Lean invocations; no host-resource retry, process signal or competing implementation seat is part of this delivery |
| Prior exposure | computed | `repo-prior-exposed`; source conventions and mathematical proof are disclosed in #20617 |
| Literature status | open | Searched-scope result in Gap; completeness `ASSUMED-UNVERIFIED` |

### What the settlement shows

**Proved, kernel-checked:** `resultSufficiency` permits arbitrary lattices and replaces log-submodularity by supermodularity of the reciprocal. `result` settles the source's original positive monotone supermodular and log-submodular formulation.

**Proved in prose:** combining the source's Theorem 4 with `resultSufficiency` characterizes the triangle inequality, for strictly positive $f$, by monotonicity and supermodularity of $f$ and $1/f$. This uses a literature-attested necessity theorem; the module proves only sufficiency. No additional theorem from the source is needed to prove either delivered result.

**Open for Eq. (17).** Separation, sharpness beyond the stated assumptions and further relaxations of strict positivity lie outside the two sufficiency theorems.

## ASSUMED-UNVERIFIED

Literature completeness, the blocked citation-index queries and the source's necessity theorem as Lean evidence remain unverified. Model-family distinctness of producing carriers is not established. The escape registrations remain unfinished under #21649.

The item 3 literature screen in #43787 found no follow-up resolution in its search scope. The Semantic Scholar citation query returned HTTP 429. Literature completeness for item 3 is `ASSUMED-UNVERIFIED`.
