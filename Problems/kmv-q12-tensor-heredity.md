---
slug: kmv-q12-tensor-heredity
bibkey: kaygorodov2026evolution
doi: 10.48550/arXiv.2610.22248
url: https://arxiv.org/abs/2610.22248v1
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/EvolutionAlgebras/TensorProductHeredityRefutation.result
---

# Kaygorodov–Martín González–Viruel Question 12 on tensor products

## Problem

Ivan Kaygorodov, Cándido Martín González and Antonio Viruel ask the following in *Evolution algebras: a survey of results and a list of open problems*, §2.2.2, Question 12, p. 22. [Source text](https://arxiv.org/html/2610.22248v1#Thmquestion12)

> Characterise the evolution algebras all of whose subalgebras are evolution algebras. Is this property detected by the graphs? Is it preserved by tensor products and direct sums? What about ideals?

The selected assertion quantifies over every field and every pair of finite-dimensional evolution algebras over that field. If both algebras are hereditary, their algebraic tensor product over the field is hereditary. Here a hereditary algebra requires every multiplication-closed linear subspace, including zero and the whole space, to be an evolution algebra under its inherited product. An evolution algebra has a commutative bilinear multiplication and an actual natural basis, with zero mixed products between distinct basis vectors. The natural basis of a closed subspace is intrinsic to that subspace.

The Lean proposition uses coordinate spaces $\mathrm{Fin}(m)\to K$ and $\mathrm{Fin}(n)\to K$ for all finite dimensions, including zero. Its four premises require each factor to be an evolution algebra and to be hereditary. Tensor multiplication is the bilinear extension of $(x\otimes y)(x'\otimes y')=(xx')\otimes(yy')$, as specified on basis tensors by Yolanda Cabrera Casado, Dolores Martín Barquero, Cándido Martín González and Alicia Tocino in *Tensor product of evolution algebras*, Definition 3.1. Lean uses Mathlib's tensor product and its pure-tensor product law. [Definition 3.1](https://arxiv.org/pdf/2111.06114v1#page=3) · [Mathlib's tensor product of bilinear maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/TensorProduct/Map.lean#L199-L226)

## Motivation

The tensor product of the two factors has a natural tensor basis. The counterexample shows that a closed subspace can have no natural basis even when both factors are hereditary.

## Gap

The preregistration records a bounded search of the survey, related literature and repository results. The cited tensor-product paper supplies the multiplication convention and studies other preservation properties. The existing direct-sum result addresses the other operation in the same question. [#35398](https://github.com/the-omega-institute/trureturing/issues/35398) · [Direct-sum dossier](kmvq12.md)

## Route

Over $\mathbb F_2$, use two copies of the two-dimensional algebra with basis $e_0,e_1$, zero mixed products and $e_0^2=e_1^2=e_0+e_1$. The entire factor has this natural basis, and every proper closed subspace has dimension at most one and therefore admits a natural basis.

Order the tensor basis by $(0,0),(0,1),(1,0),(1,1)$. Its four squares equal $w=(e_0+e_1)\otimes(e_0+e_1)$, with coordinates $(1,1,1,1)$, and its mixed basis products vanish. Multiplication is therefore $(x\cdot y)w$ in these coordinates. The even-parity hyperplane is the kernel of coordinate sum. It contains $w$, so it is closed under multiplication. For any vector $x$ in it, $x\cdot x=\sum_i x_i^2=\sum_i x_i=0$. Yet $(1,1,0,0)$ and $(0,1,1,0)$ lie in the hyperplane and multiply to $w\ne0$.

Every diagonal product of a proposed natural basis vanishes by the square-zero property, and every off-diagonal product vanishes by naturality. Bilinearity then makes the entire restricted multiplication zero, contradicting the displayed mixed product.

## Falsifier

A failure of factor heredity, closure of the even-parity hyperplane, the mixed-product evaluation, or the basis argument would invalidate the counterexample.

## Evidence

The frozen theorem `D5/S3/QuadraticForms/EvolutionAlgebras/TensorProductHeredityRefutation.result` proves the literal negation of `claim`. It reuses `Hereditary`, `inheritedProduct` and `IsEvolutionAlgebra`. The typed Scribe binds this theorem as the refutation of the tensor-product clause. The designated refutation theorem is exempt from four-slot escape registration under CLAUDE.md §3.9.

## Triage

The affirmative tensor-product preservation claim is refuted by the frozen theorem above. The classification, graph-detection and ideals questions are outside this settlement.

## ASSUMED-UNVERIFIED

The bounded literature screen in #35398 identified no prior settlement of the exact tensor-product clause. Exhaustive literature coverage and publication priority remain unverified.
