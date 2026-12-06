---
slug: khaefi-seiedali-twisted-image-subgroup-criterion
bibkey: khaefiseiedali2026generalizedcayley
doi: 10.48550/arXiv.2611.00893
url: https://arxiv.org/abs/2611.00893v1
triage: theorem
motivation_gids:
  - D5/S3/FiniteGroups/GeneralizedCayley/TwistedImageNormalizerCriterion.result
---

# When every involutory twisted image is a subgroup

## Problem

Yasamin Khaefi and Fateme Sadat Seiedali ask in the first closing Problem on printed p. 12.

> For which finite groups $G$ is $\omega_\alpha(G)$ a subgroup of $G$ for every involutory automorphism $\alpha$?

Printed pp. 1–2 define $\omega_\alpha(G)=\lbrace\alpha(g^{-1})g:g\in G\rbrace$ and take $\alpha^2=\mathrm{id}$. [Paper v1](https://arxiv.org/pdf/2611.00893v1) · [Preregistration #40659](https://github.com/the-omega-institute/trureturing/issues/40659)

## Motivation

For each such $\alpha$, let $W=\omega_\alpha(G)$ and $N=\langle W\rangle$. The membership test asks whether $N$ is abelian and, for every $K\le N$ of relative index two, the automorphism induced by $\alpha$ on $N_G(K)/K$ is nonidentity. The universal criterion applies this test to every involutory $\alpha$ in the given finite group.

## Gap

Lemma 4.3 treats a cyclic subgroup of index two preserved by $\alpha$. Corollary 4.8 uses a characteristic cyclic subgroup of index two. The closing question ranges over all finite groups. The criterion gives a structural test throughout that range. A list or parametrization up to isomorphism remains open.

## Route

The twisted product identity implies that $N$ is normal. Involutivity makes $\alpha$ invert every element of $W$, so closure of $W$ forces $N=W$ to be abelian. When $N$ is abelian, $\alpha$ inverts $N$, and $b(g)=\alpha(g)g^{-1}$ is a conjugation cocycle with image $W$. Varying its argument by an element of $N$ shifts its value by a double. Thus $W=N$ exactly when the projected cocycle onto $N/2N$ is surjective.

The affine fixed-point count and cancellation of stabilizer signs in Burnside's sum give the surjectivity criterion for the projected cocycle. Surjectivity holds exactly when each nonzero functional has a stabilizing $h$ with translation value one. The kernels lift to the index-two subgroups $K$ of $N$. The associated stabilizer is $N_G(K)$, and translation value one is $\alpha(h)h^{-1}\notin K$. This is equivalent to movement of $hK$ in the actual normalizer quotient.

## Falsifier

A finite group and involution for which subgroup closure and the section test disagree would falsify the criterion. The intake calculation in $A_4$ exhibits the need for the section test even when $N$ is abelian. For conjugation by $x=(12)(34)$ the two nonidentity image elements multiply to the omitted $x$. Here $N=V_4$, and the induced action on $N_G(\langle x\rangle)/\langle x\rangle$ is the identity. [Calculation in #40659](https://github.com/the-omega-institute/trureturing/issues/40659)

## Evidence

The group-level equivalence is proved by `D5/S3/FiniteGroups/GeneralizedCayley/TwistedImageNormalizerCriterion.result`. The per-involution induced action is checked by `D5/S3/FiniteGroups/GeneralizedCayley/TwistedImageNormalizerCriterion.twistedImage_isSubgroup_iff_normalizerSectionCriterion`. The uniform affine equivalence is proved by `D5/S3/FiniteGroups/GeneralizedCayley/FiniteAffineOrbit.surjective_iff`. The four-slot escape audits remain unfinished. [Audit #40671](https://github.com/the-omega-institute/trureturing/issues/40671)

## Triage

`theorem`. The first question has a structural membership criterion for every finite group.

### What the settlement shows

- **Proved.** The stabilizer cancellation in the affine criterion gives the section obstruction after saturation by doubles and the character-kernel correspondence. The group-level theorem applies it to all indicated automorphisms. The identity gives $W=N=1$ and a vacuous index-two condition, so the same class results under the exact-order-two convention.
- **Proved.** The criterion supplies a test for the subgroup premise of the second closing Problem. Its regularity parameters are characterized separately by `D5/S3/FiniteGroups/GeneralizedCayley/SubgroupRegularSet.result`. [Second-Problem dossier](khaefi-seiedali-generalized-cayley-regular-subgroups.md)
- **Open.** A parametrization of the qualifying groups up to isomorphism.

## ASSUMED-UNVERIFIED

The prior-art screen was partial. The accessible comparison papers have different automorphism or coset quantifiers. MathDB requests returned HTTP 403, the OpenAlex citing-works and author-works queries and Semantic Scholar metadata returned HTTP 429, and Discrete Mathematics 349(2), 114805 was accessible in metadata only. Historical priority remains unverified. [Search boundary in #40659](https://github.com/the-omega-institute/trureturing/issues/40659)
