---
slug: ta-2026-remark-6-3-free-quandle-quotients
bibkey: ta2026mediallatinquandles
doi: 10.48550/arXiv.2602.08875
url: https://arxiv.org/abs/2602.08875v2
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Quandles/PresentedQuandle.lift_unique
---

# Ta’s two free commutative quandle quotients

## Problem

Lực Ta, *On medial Latin quandles and affine modules*, arXiv:2602.08875v2, Remark 6.3, asks whether both of the named nonmedial commutative quandles D(1) and D(3) are quotients of the free commutative quandle on X whenever X is finite and has at least four elements. [Original PDF](https://arxiv.org/pdf/2602.08875v2) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/36069)

## Motivation

The two quotients exhibit nonmediality of the free commutative quandle beginning at rank four. A surjective quandle homomorphism from a medial quandle would force the target to satisfy the medial identity.

## Gap

Corollary 6.2 establishes the medial description for ranks one through three. The cited classification identifies the two 81-element nonmedial models. Remark 6.3 still requires a generating set of size four for each specific model and the resulting surjections in the full range.

## Route

Use the two coordinate models from Stanovský’s Examples 2.3 and 3.4. The D(1) generators are zero and basis vectors two, three and four. The D(3) generators are zero and its three coordinate basis vectors. The action at zero recovers the loop operation. Powers of the axis generators give the individual coordinates, and an associator of the three noncentral generators supplies the remaining central coordinate in D(1). It equips the existing presented-quandle carrier with the commutativity relations and uses the established evaluation map and uniqueness theorem. Each assignment of four distinct generators to the specified coordinate values extends to a surjective homomorphism. [Coordinate models](https://arxiv.org/pdf/1505.06609v2)

## Falsifier

A wrong coordinate operation, an omitted target, a missing coordinate in either generation argument, or an extra hypothesis restricting the generator types would invalidate this settlement. Both quandle operations, both nonmedial witnesses and both arbitrary finite-rank surjections appear in the formal result.

## Evidence

The Lean statement describes the free universal property, both nonmedial targets and both surjective maps. [Formal theorem](../D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.lean) · [Source note](../Library/FiniteGroups/ta2026mediallatinquandles.md)

## Triage

- **Proved in Lean.** The two exact targets are quotients for every finite rank at least four.
- The two explicit nonmedial targets supply the failure of mediality at every such rank.

## ASSUMED-UNVERIFIED

Global priority outside the bounded literature and duplicate checks linked in the preregistration remains unverified.
