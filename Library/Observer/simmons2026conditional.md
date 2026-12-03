---
bibkey: simmons2026conditional
authors: Robin Simmons
year: 2026
title: Conditional detection times are local observables in quantum field theory
doi: null
url: https://arxiv.org/abs/2612.00097v1
claim: Section VII.1 asks about boundedness of the translated conditional time effects for a bounded interval. In the Minkowski vacuum representation their identity-input truncations diverge.
strata_touched:
  - D5/S3/Quantum/ClockGlobalContrast
license: citation-only
triage: anchor
---

# Conditional time observables and a finite clock recovery formula

Simmons studies conditional detection-time POVMs in quantum field theory.
The discussion after Eq. (54) leaves a boundedness question for operators
built by integrating translated conditional effects for a bounded interval.
[Section VII.1](https://arxiv.org/html/2612.00097v1#S7.E54)

For the bounded-operator question in the stated vacuum representation,
the scalar measure of the conditional effect in the vacuum is equivalent
to Lebesgue measure. The first direction is immediate from the defining
operator integral. For the second, a set of positive Lebesgue measure has
positive unnormalized vacuum expectation. Conditional normalization
makes its local positive effect nonzero, and vacuum separation makes
the normalized vacuum expectation positive. The conditional family
translates covariantly, so the vacuum expectation of the Eq. (54)
identity-input integral with translation cutoff ([-R,R]) and time
smearing (J) equals (2Rmu(J)). The scalar density diverges almost
everywhere on the window. The proof uses Section II's invariant-vacuum
argument and the local normalized effects of Section V.
[Vacuum proof](../../Blueprint/D5/S3/Quantum/ClockGlobalContrast.md#vacuum-divergence-of-translated-conditional-effects) · [Formalization request #1225](https://github.com/the-omega-institute/trureturing-requests/issues/1225)

Every positive-measure smearing at identity input has a nondense
finite form domain. A phase-corrected mean-ergodic average projects
onto the corresponding point spectrum, where finite integrated
response forces the observed component to vanish. With forward-cone
spectrum and bounded-energy Reeh–Schlieder separation, the full-window
normalization has no dark subspace, and the finite domains of any
complete finite partition have zero intersection.
[Domain proof](../../Blueprint/D5/S3/Quantum/ClockGlobalContrast.md#finite-form-domains-of-translated-conditional-effects) · [Witten, §§2.3–2.4](https://arxiv.org/html/1803.04993#S2.SS3) · [Brunetti–Fredenhagen](https://arxiv.org/abs/quant-ph/0103144) · [Formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1225#issuecomment-7356875935)

In the finite observer model, a specified time generator and a pure clock
give a total-energy pinching channel. The error of optimal deterministic
recovery in half-diamond distance is \(1-\min_p p^\mathsf{T}Gp\), where \(G\)
is the overlap Gram matrix of translated clock amplitudes. The sector
decoder attains this value against every CPTP decoder. Optimizing the clock
state for a fixed spectrum gives \(1-\min_p\lambda_{\max}(B_p)\) via a
lossless positive-matrix lift and convex minimax. The formula distinguishes
entrywise visibility from channel recovery. [Finite proof](../../Blueprint/D5/S3/Quantum/ClockGlobalContrast.md#optimal-deterministic-recovery-with-a-finite-clock) · [Formalization request #1224](https://github.com/the-omega-institute/trureturing-requests/issues/1224)

Bartlett, Rudolph, Spekkens and Turner, Section IV, obtain the sector
decoding construction in the uniform consecutive clock and adjacent qubit
case. Marvian and Spekkens supply mode selection under the time action.
Finite regional reconstruction in Harlow supplies a channel left inverse.
The bridge to the physical record additionally assumes covariance for the
specified generators. Gu et al. ask for a Lorentzian extension of their
geometric reconstruction. The geometric Lorentzian extension remains open. [Finite reference frame](https://arxiv.org/abs/0812.5040) · [Modes of asymmetry](https://arxiv.org/abs/1312.0680) · [Regional reconstruction](https://arxiv.org/abs/1607.03901) · [Geometric outlook](https://arxiv.org/html/2609.21471v4#S6)
