---
slug: kmv-q12-heredity-graph-detection
bibkey: kaygorodov2026evolution
doi: 10.48550/arXiv.2610.22248
url: https://arxiv.org/abs/2610.22248v1
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/EvolutionAlgebras/HeredityGraphRefutation.result
---

# Kaygorodov–Martín González–Viruel Question 12: graph detection of heredity

## Problem

Ivan Kaygorodov, Cándido Martín González and Antonio Viruel ask the following in *Evolution algebras: a survey of results and a list of open problems*, §2.2.2, Question 12, p. 22. [Question 12](https://arxiv.org/html/2610.22248v1#Thmquestion12)

> Characterise the evolution algebras all of whose subalgebras are evolution algebras. Is this property detected by the graphs? Is it preserved by tensor products and direct sums? What about ideals?

The selected assertion is the affirmative graph-detection clause for one associated support digraph per presented natural basis. The Lean claim quantifies over a characteristic-zero field, two module carriers, one finite index type, two bilinear products, and two bases. It requires both products to be evolution algebras and explicitly requires the two presented bases to have zero mixed products. Equality of the directed supports on the common index type is asserted to imply equivalent heredity status. Heredity requires an intrinsic natural basis for every multiplication-closed linear subspace under its inherited product. [Issue #42104](https://github.com/the-omega-institute/trureturing/issues/42104)

## Motivation

The survey's section 1.1, p. 3 attaches to an algebra and a natural basis a digraph with an arrow $i\to j$ when the coefficient of the $j$th basis vector in the square of the $i$th basis vector is nonzero. The survey calls this graph “the single most useful tool of the theory.” [Survey note](../Library/QuadraticForms/kaygorodov2026evolution.md)

Question 12 also asks about preservation under direct sums and tensor products. Question 27 asks about basis independence of a separate graph invariant, balance. [Direct-sum dossier](kmvq12.md) · [Tensor-product dossier](kmv-q12-tensor-heredity.md) · [Graph-balance dossier](kmv27-evobalance.md)

## Gap

Equal directed support can discard coefficient information needed to decide heredity. The two witnesses exhibit this loss for a single associated support digraph. Detection from the entire collection of graphs over all natural bases is a separate assertion.

## Route

The declaration `D5.S3.QuadraticForms.EvolutionAlgebras.HeredityGraphRefutation.claim` expresses the single-graph assertion. The theorem `D5.S3.QuadraticForms.EvolutionAlgebras.HeredityGraphRefutation.result` refutes it using two algebras over $\mathbb Q$.

Over `ℚ`, the first witness is the scalar-output algebra defined by the standard dot product on `Fin 3 → ℚ`, with output the all-ones vector. Its symmetry and an orthogonal-basis theorem for the restriction to every closed subspace prove heredity. The second witness has square-coordinate columns

$$(-3,1,2),\quad (4,-1,-3),\quad (8,-3,-5).$$

Both standard coordinate bases are natural and give the same complete associated digraph, including all three loops. Every column above sums to zero, so every product in the second algebra lies in the plane $x_0+x_1+x_2=0$. With respect to the plane basis $(-3,2,1)$, $(2,-1,-1)$, the inherited product is

$$(s,t)(u,v)=(su,sv+tu),$$

the dual-number multiplication. Every proposed natural basis would force the scalar and nilpotent coordinate functionals to be proportional, while evaluation at the second basis vector gives scalar coordinate zero and nilpotent coordinate one. Hence the plane has no natural basis and the second algebra is not hereditary.

## Falsifier

The witness requires both coordinate bases to be natural, their adjacency relations to agree on all nine ordered pairs, and every closed subspace of the first algebra to admit an intrinsic natural basis. For the second algebra, the plane must be multiplication-closed, have the displayed dual-number product, and admit no natural basis. Failure of any of these checks invalidates the counterexample.

## Evidence

The utility header designates `D5.S3.QuadraticForms.EvolutionAlgebras.HeredityGraphRefutation.result` as a `kind=certified-instance` with `basis=refutes` targeting `claim`. The closed definition has literal type `Prop` and the theorem has literal type `¬ claim`. The Scribe binds one `OpenProblemResolutionClaim` with resolution `Refuted` to this dossier for issue #42104.

Under CLAUDE.md §3.9, the refutation exemption applies to the actual full name of the unique included declaration whose final name segment matches the header's `result=` selector within the specified compiled module. A missing or ambiguous match grants no exemption. The designated theorem requires zero four-slot registrations, is excluded from registration-completion accounting, and produces no `DTR-Unregistered`. Other public theorems or lemmas remain subject to the ordinary audit. The public `claim` is a definition and the witness theorems are private. Utility admission, kernel checking and axiom checking still apply.

## Triage

| Item | Status | Boundary |
| --- | --- | --- |
| A single presented associated digraph detects heredity in the stated characteristic-zero setting. | refuted | `result` supplies two rational products with equal presented graphs and different hereditary status. |
| Detection from the full collection of graphs over all natural bases. | Outside this settlement | The counterexample compares the graphs of the two specified bases. |
| The characterization and ideal clauses of Question 12. | Outside this settlement | The conclusion concerns graph detection for those presentations. |

## ASSUMED-UNVERIFIED

The source note and the cited arXiv version are fixed above. Exhaustive literature priority and equivalence with later publication versions are outside this delivery.
