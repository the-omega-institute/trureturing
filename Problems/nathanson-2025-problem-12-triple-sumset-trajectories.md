---
slug: nathanson-2025-problem-12-triple-sumset-trajectories
bibkey: nathanson2025sumsets
doi: 10.1007/s10474-025-01559-7
url: https://arxiv.org/abs/2411.02365v5
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/NathansonTripleSumsetTrajectories.three_element_sumset_trajectories
---

# Nathanson Problem 12 on three-element sumset trajectories

## Problem

> Problem 12. Compute $R^\sharp_{\mathbb Z}(\ell,3)$ for $\ell\ge4$.

Here $R^\sharp_{\mathbb Z}(\ell,3)$ is the set of tuples $(|A|,|2A|,\ldots,|\ell A|)$ over all three-element subsets $A$ of $\mathbb Z$. Each $hA$ is the ordinary $h$-fold sumset, with repetitions allowed. [Nathanson, §7, Problem 12, arXiv:2411.02365v5, p. 17](https://arxiv.org/pdf/2411.02365v5#page=17)

For every natural $\ell\ge4$, the prefix set and its cardinality are given by
$$
R^\sharp_{\mathbb Z}(\ell,3)
 = \{(v_b(1),\ldots,v_b(\ell)):2\le b\le\ell+1\},
 \qquad
 |R^\sharp_{\mathbb Z}(\ell,3)|=\ell,
 \qquad
 v_b(h)=\binom{h+2}{2}-\binom{\max(h+2-b,0)}{2}.
$$
The interval for $b$ is inclusive. Each profile is realized by $\{0,1,b\}$, and each witness uses the same $A$ at every coordinate.

## Motivation

This tier-1 problem was preregistered under the open-problem-resolution basis. The existing library note is `D5/L/Convexity/nathanson2025sumsets`. [Preregistration #42098](https://github.com/the-omega-institute/trureturing/issues/42098) · [Library note](../Library/Convexity/nathanson2025sumsets.md)

## Gap

Nathanson's Theorem 9 states the spectrum at a fixed $h$. Its proof normalizes each triple to $\{0,a,b\}$ and counts its canonical coefficient pairs, with a single $b$ determining the counts at all orders. Shin's Corollary 2.7 states the fixed-order three-point spectrum, and its proof gives the same counts from a single Hilbert series $(1-z^b)/(1-z)^3$, where $b$ denotes the degree of the generator. These proofs give the counts for one triple simultaneously across orders. Nathanson's §7 lists the three prefixes of length 3. Problem 12 asks for the distinct prefixes at every length $\ell\ge4$. The classification identifies precisely when two profiles agree through order $\ell$. [Nathanson, Theorem 9 and proof, pp. 15–16](https://arxiv.org/pdf/2411.02365v5#page=15) · [Shin, Corollary 2.7 and proof](https://arxiv.org/pdf/2609.01690v1)

## Route

Sort the triple as $u<v<w$, subtract $u$, and divide the two positive differences by their gcd to get $0<a<b$ with $\gcd(a,b)=1$. The integer affine map preserves each sumset cardinality by acting on the $h$-fold sumset with translation $hu$ and the same nonzero scale. A sum in the normalized set has the form $xa+yb$ with $x,y\ge0$ and $x+y\le h$. Writing $x=r+bq$ replaces $(x,y)$ by $(r,y+aq)$, preserving the sum and keeping the coefficient total at most $h$ because $a<b$. Coprimality makes the representation unique for $0\le r<b$. The upper summation limit for $r$ is $\min(b-1,h)$, since $r$ cannot exceed $h$. Subtract the triangular count for $r\ge b$ from the full triangular count to obtain $v_b(h)$. [Nathanson, proof of Theorem 9, p. 16](https://arxiv.org/pdf/2411.02365v5#page=16)

At all orders $h<b$, the subtracted binomial is zero. At $h=b$ it is one. Thus for $2\le b<c\le\ell+1$, coordinate $h=b$ distinguishes the two prefixes. Every $b\ge\ell+1$ has the saturated prefix through $\ell$, so any triple has the profile indexed by $\min(b,\ell+1)$. Each of the $\ell$ listed profiles is attained by $\{0,1,b\}$.

The public declaration `D5/S3/Arith/Additive/NathansonTripleSumsetTrajectories.three_element_sumset_trajectories` has the following type. The zero-based $i$ represents $h=i.\mathrm{val}+1$.

```lean
(ℓ : ℕ) (hℓ : 4 ≤ ℓ) :
    let profile : ℕ → Fin ℓ → ℕ := fun b i =>
      (i.val + 1 + 2).choose 2 - (i.val + 1 + 2 - b).choose 2
    let trajectories := (Finset.Icc 2 (ℓ + 1)).image profile
    trajectories.card = ℓ ∧ ∀ t : Fin ℓ → ℕ,
      t ∈ trajectories ↔ ∃ A : Finset ℤ, A.card = 3 ∧
        ∀ i : Fin ℓ, t i = ((i.val + 1) • A).card
```

## Falsifier

An integer triple whose prefix lies outside the stated image, an image profile with no realizing triple, or a collision between two listed indices at an admissible $\ell$ would contradict the classification or its cardinality.

## Evidence

The Lean proof counts canonical coefficient pairs and separates prefixes at the first deficit. The corresponding Reg registration selects the cardinality of the witness $A$ and has validated source binding. The continuation slot is `.unknown`.

## Triage

The settling declaration uses `admission_basis: open-problem-resolution (#42098; Proved)` and `utility: none`. Its stated scope is every finite length $\ell\ge4$ for ordinary sumsets of three-element subsets of $\mathbb Z$.

## ASSUMED-UNVERIFIED

The bounded preregistration screen covered repository issue and PR records and selected citing works, including arXiv:2609.01690, 2607.18694, 2607.29535 and 2610.02216. It found no explicit equality for the length-$\ell$ prefix set. Coverage of later versions and publication priority remain unverified. [Preregistration #42098](https://github.com/the-omega-institute/trureturing/issues/42098) · [OpenAlex citation index](https://openalex.org/W4414428823)
