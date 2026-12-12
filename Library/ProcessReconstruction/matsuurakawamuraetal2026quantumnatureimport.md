---
bibkey: matsuurakawamuraetal2026quantumnatureimport
authors: Shunji Matsuura, Yoji Kawamura, Joseph Salfi, Franco Nori, Eloïse Baril, and Satoshi Iso
year: 2026
title: "Quantum Nature Import"
doi: 10.48550/arXiv.2612.13846
url: https://arxiv.org/abs/2612.13846v1
claim: "The unamplified oracle decoder has an exact accepted overlap for a pure input. Theorem 4 controls coherent decoder error, and Section VII.3 asks for Lindbladian extensions and recovery using jump records."
strata_touched:
  - D5/S3/Quantum/EnvironmentRecords
license: citation-only
triage: anchor
---

# Acceptance and conditional fidelity in Quantum Nature Import

Proposition 1 expresses the ideal acceptance and pure-target fidelity
through the reduced natural-system channel. Theorem 4 gives a stability
bound in Hamiltonian fitting error for a coherent mirror. The analytic
results below use the full unamplified circuit and compare a perturbation
of either the natural interaction or the mirror channel with its ideal
value. [Quantum Nature Import, §§III.2, IV.1 and VII.3](https://arxiv.org/html/2612.13846v1)

Let $n$ be the dimension of the natural system, $\delta$ the unhalved
diamond distance on the perturbed side, and $p_{\max}$ the larger of the
ideal and perturbed positive acceptance probabilities.

- For an arbitrary CPTP perturbation of the mirror with the natural
  unitary fixed, the conditional fidelity changes by at most
  $(1+1/n)\sqrt{n}\,\delta/\sqrt{p_{\max}}$. The normalized Choi
  operator of an adjoint probe map controls the two accepted weights.
  The purity of the ideal natural output bounds the prefactor. Weyl
  controlled unitaries followed by a Poisson unitary jump force the
  $\sqrt{n}$ dimension dependence in a bound of this form.
- For an arbitrary CPTP perturbation of the natural channel with the
  ideal mirror fixed, the bound is $\delta/(2p_{\max})$. The joint
  target and acceptance effects are nested, so normalized subtraction
  uses an observable of spectral range at most one. An explicit
  block unitary and a Poisson jump on the full natural register
  force the inverse-acceptance exponent one uniformly in dimension.

Both witnesses use a time-homogeneous Lindblad layer after the ideal
unitary, with a single unitary jump selected for that circuit. When
a specified counter misses a single jump with fixed probability
$\eta$, the retained no-click fidelity tends to $2/(2+\eta)$ in both
families. The normalized error depends on the false accepted weight
among the retained outcomes. The assumptions include access to the
specified record instrument when conditioning on no click.
[Proofs and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1940)
