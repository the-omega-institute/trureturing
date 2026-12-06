---
bibkey: hirchegeorgenuradhawilde2026conditional
authors: Christoph Hirche; Ian George; Theshani Nuradha; Mark M. Wilde
year: 2026
title: "Conditional contraction coefficients and their applications to quantum networks"
doi: null
url: https://arxiv.org/abs/2608.27171v1
claim: "For a quantum channel N and a generalized divergence D, the conditional contraction coefficient is η^Δ_D(N) := sup over |R| and ρ_RA ≠ σ_RA of [D((id ⊗ N)(ρ_RA)‖(id ⊗ N)(σ_RA)) − D(ρ_R‖σ_R)] / [D(ρ_RA‖σ_RA) − D(ρ_R‖σ_R)] (Eq. (2.14)), optimized over pairs with a strictly positive finite denominator (Remark 2). The hockey-stick divergence is E_γ(ρ‖σ) := Tr(ρ − γσ)_+ (Eq. (5.1)). For the trace distance (γ = 1), η^c_Tr(N) and η^Δ_Tr(N) are optimized by orthogonal states (Proposition 8). §9 asks whether, for the hockey-stick divergence, the optimization can be restricted to orthogonal states, which would imply monotonicity of the coefficient in γ."
strata_touched:
  - D5/S3/Quantum/Divergence/ConditionalHockeyStickOrthogonalReduction
  - D5/S3/Quantum/Divergence/ConditionalExpansion/BellCenteredConditionalTraceGap
  - D5/S3/Quantum/Divergence/ConditionalExpansion/ReverseDoeblinRefutation
  - D5/S3/Quantum/Divergence/ConditionalExpansion/DerivativeFreeHarmonicCongruence
  - D5/S3/Quantum/Divergence/ConditionalExpansion/FilteredChannelConditionalGap
  - D5/S3/Quantum/Divergence/CompleteHockeyStickRefutation
  - D5/S3/Quantum/Divergence/CompleteHockeyStickBasisSupport
  - D5/S3/Quantum/Divergence/CompleteHockeyStickChoiSupport
  - D5/S3/Quantum/Divergence/CompleteHockeyStickChoiConverse
  - D5/S3/Quantum/Divergence/CompleteHockeyStick/NonlinearCurve
  - D5/S3/Quantum/Divergence/FaithfulConditionalGap
  - D5/S3/Quantum/Divergence/UmegakiChannelSupportedExtension
  - D5/S3/Quantum/Divergence/UmegakiSupportedMoorePenrose
  - D5/S3/Quantum/Divergence/ConditionalExpansion/BellKernelLimit
  - D5/S3/Quantum/Divergence/ConditionalExpansion/DirectBellKrausRecovery
  - D5/S3/Quantum/Divergence/ConditionalExpansion/HeraldedRecoveryUpperBound
  - D5/S3/Quantum/Divergence/ConditionalExpansion/HeraldedRecoveryLowerBound
  - D5/S3/Quantum/Divergence/ConditionalExpansion/SharpFilteredRecoveryFactor
  - D5/S3/Quantum/Divergence/ConditionalExpansion/FilteredBellKernelUpperBound
  - D5/S3/Quantum/Divergence/ConditionalExpansion/FilteredBellRestriction
  - D5/S3/Quantum/Divergence/ConditionalExpansion/DattaHolevoExactBenchmark
license: citation-only
triage: anchor
---

# Hirche, George, Nuradha and Wilde, conditional contraction coefficients

C. Hirche, I. George, T. Nuradha and M. M. Wilde, *Conditional contraction coefficients and their applications to quantum networks*, arXiv:2608.27171 [quant-ph] (v1 of 27 August 2026, the only version listed).

## Verified locator

DOI: null

Source: https://arxiv.org/abs/2608.27171v1

No DOI or journal reference is listed in the arXiv metadata. The text was read from the PDF https://arxiv.org/pdf/2608.27171v1:
- p. 8, Definition 2, Eqs. (2.12)–(2.14);
- p. 9, Remark 2;
- §2.5, Definition 3, Eq. (2.42), conditional expansion;
- p. 37, §5, Eqs. (5.1)–(5.2);
- p. 40, Proposition 8 and Remark 6;
- §5, Theorem 6, Eq. (5.17), and Proposition 9, Eq. (5.26);
- §5, paragraph immediately after Proposition 9, conditional reverse Doeblin question;
- §5, Proposition 10, Eqs. (5.38)–(5.39), classical witness family;
- p. 72, §9, the first open problem.
- p. 72, §9, the second open problem (faithful-divergence separation).
- p. 72, §9, the fourth bullet (nonlinear strong data processing with references).

## Source statements

Definition 2, Eq. (2.13) (p. 8), gives the complete coefficient as the supremum of joint output-to-input divergence ratios over arbitrary finite reference systems and pairs with equal reference marginals.

Definition 2 (p. 8): "the conditional contraction coefficient as η∆_D(N) := sup_{|R|, ρRA≠σRA} [D((id ⊗ N)(ρRA)∥(id ⊗ N)(σRA)) − D(ρR∥σR)] / [D(ρRA∥σRA) − D(ρR∥σR)]. (2.14)"

Remark 2 (p. 9): "The optimization is should be over states such that ∞ > D(ρRA∥σRA) − D(ρR∥σR) > 0, which is a strictly stronger constraint than just ρRA ≠ σRA. … As a general rule, in this paper, all ratio optimizations are over strictly positive and finite denominators."

§5 (p. 37): "The hockey-stick divergence is defined as [52] Eγ(ρ∥σ) := Tr(ρ − γσ)+ (5.1) = sup_{0≤M≤I} Tr[M(ρ − γσ)], (5.2) where (A)+ denotes the positive part of a Hermitian matrix A."

Proposition 8 (p. 40): "For a channel N : A → B, the coefficients ηc_Tr(N) and η∆_Tr(N) are optimized by orthogonal states".

§9 (p. 72): "When considering the hockey-stick divergence, can the optimization in the contraction coefficient be restricted to orthogonal states, similar to Proposition 8? This would directly imply that the associated contraction coefficient is monotone in γ, which in turn would have applications similar to the results in [7]."

## Reading used by the repository

The first question is read for the conditional coefficient η^Δ_{E_γ} with γ ≥ 1. That orthogonal-reduction result does not address the complete coefficient η^c.

For finite systems A and B and a channel N : A → B, the ratio set S_γ(N) consists of the ratios [E_γ((id ⊗ N)ρ‖(id ⊗ N)σ) − E_γ(ρ_R‖σ_R)] / [E_γ(ρ‖σ) − E_γ(ρ_R‖σ_R)]. These range over every finite reference system R and all density matrices ρ, σ on R ⊗ A with a strictly positive denominator. S^⊥_γ(N) is its subset from pairs with ρσ = 0.

The repository proves two statements:
- S_γ(N) = S^⊥_γ(N) for every γ ≥ 1;
- S_γ(N) = S_δ(N) for all γ, δ ≥ 1, so η^Δ_{E_γ}(N) does not depend on γ ≥ 1.

In the formal numerator, the subtracted reference marginals are taken of the output states (id ⊗ N)ρ and (id ⊗ N)σ; they equal ρ_R and σ_R because N is trace preserving.

## Conditional trace-distance expansion

Equation (2.42) takes the infimum of the conditional retention ratio over all
finite references and pairs with strictly positive denominator. Theorem 6,
Eq. (5.17), preserves conditional trace-distance ratios under orthogonal
reduction. Proposition 9, Eq. (5.26), applies this to the conditional expansion
infimum.
[Eq. (2.42)](https://arxiv.org/html/2608.27171v1#S2.EGx43) ·
[Theorem 6](https://arxiv.org/html/2608.27171v1#Thmtheorem6) ·
[Proposition 9](https://arxiv.org/html/2608.27171v1#Thmproposition9)

`ConditionalExpansion.BellCenteredConditionalTraceGap.bell_padded_gap`
gives a repository-derived orthogonal pair on a reference of size $d+1$,
where $d$ is the input dimension. For the Bell projector $P$, let $C=I-P$,
$D=d^2-1$, and $0<\varepsilon\le D$.
The input gap is $\varepsilon/D$ and the conditional trace-distance ratio is
$\operatorname{Tr}[(\varepsilon\operatorname{amp}_N(P)-\operatorname{amp}_N(C))_+]/\varepsilon$,
where $\operatorname{amp}_N=\operatorname{id}\otimes N$. The output gap and the
ratio for this pair each vanish exactly when
$\varepsilon\operatorname{amp}_N(P)\le\operatorname{amp}_N(C)$ in Loewner order.
Under this domination the pair attains zero in the orthogonal ratio set.

The paragraph immediately after Proposition 9 asks whether the reverse Doeblin
lower bound for complete trace-distance expansion extends to conditional
expansion.
[Text after Proposition 9](https://arxiv.org/html/2608.27171v1#S5.p13)

The reverse Doeblin coefficient is the infimum of feasible weights $p$ for
which a CPTP postprocessor degrades $N$ to $Z\mapsto (1-p)Z+p\operatorname{Tr}(Z)X$
with $X$ Hermitian. The proposed lower bound by one minus this infimum is
equivalent to bounding every admissible conditional ratio below by $1-p$ for
every feasible weight in $[0,1]$.
[George et al., arXiv:2503.22823v3, (6.54)](https://arxiv.org/html/2503.22823v3#S6.E54) ·
[(6.55)](https://arxiv.org/html/2503.22823v3#S6.E55) ·
[Proposition 33](https://arxiv.org/html/2503.22823v3#Thmproposition33)

`ConditionalExpansion.ReverseDoeblinRefutation.result` proves that the
pointwise bound is false. For qubit half-depolarization, the identity
postprocessor realizes $p=1/2$ and $X=I/2$ on all input matrices. With a qubit
reference and joint diagonals $(1,0,0,0)$ and $(0,1/4,3/4,0)$ in reference-first
order, the input, reference and output trace distances are $1$, $3/4$ and $3/4$.
The denominator is $1/4$ and the conditional ratio is zero, violating the
lower bound of $1/2$ from this feasible weight.

The classical pair formulas (5.38)–(5.39) in the proof of Proposition 10
give the formal witness at $\gamma=4$ after relabeling both binary systems.
The trace-distance evaluation uses those formulas independently of the
crossover parameter relation used in Proposition 10.
[Proposition 10](https://arxiv.org/html/2608.27171v1#Thmproposition10)

Hirche's 2024 proof of vanishing ordinary hockey-stick expansion for qubit
depolarization also implies the conditional trace-distance failure. For input
states $\alpha,\beta$, give the first state weight $1/\gamma$ on $\alpha$ and
the remaining weight on a second reference flag. Place all of $\beta$ on the
first flag of the other state. The joint trace distance minus the reference
distance is $E_\gamma(\alpha\|\beta)/\gamma$, before and after the channel.
[Hirche, Appendix B-B, Eqs. (B.10)–(B.16)](https://arxiv.org/abs/2405.00105v2)

The repository's harmonic congruence inequality uses the effect formula in
Eq. (5.2). For a Hermitian matrix $X$, a projection $Q$, and a positive
definite matrix $W$ commuting with $Q$, set $S=W^{1/2}$ and
$B=QX_+Q+(I-Q)X_-(I-Q)$. If $\delta=\operatorname{Tr} B>0$, the result bounds
$\operatorname{Tr}(SXS)_-+\operatorname{Tr}(QSXS)$ below by
$\delta^2/\operatorname{Tr}(W^{-1}B)$. Taking $Q$ from the negative spectrum
of the reference marginal makes this a matrix estimate for the conditional
gap in Eq. (2.42). The argument uses orthogonality of two modified ranges.
[Eq. (5.2)](https://arxiv.org/html/2608.27171v1#S5.E2)

`FilteredChannelConditionalGap` constructs the finite CPTP channel
$N_G(X)=G^{1/2}(X\otimes I_E/e)G^{1/2}$ for $G>0$ and
$\operatorname{Tr}_E(G)/e=I_A$, where $e=\dim E>0$. For every Hermitian
joint input and every finite reference, its conditional negative-trace gap
is at least $1/k$ times the input gap if $L=\operatorname{Tr}_E(G^{-1})/e\le kI_A$
and $k>0$. With nonempty input, $k=\|L\|_\infty$ gives a lower bound on every
admissible conditional hockey-stick ratio, including trace distance at
$\gamma=1$. This is a repository-derived bound for the conditional
optimization of Eq. (2.42). The complete bound in George et al.,
Proposition 33, Eqs. (6.56)–(6.60), uses equal reference marginals.
The sharp comparison and attainment for the Datta–Holevo family are established below.
[Eq. (2.42)](https://arxiv.org/html/2608.27171v1#S2.EGx43) ·
[George et al., Proposition 33](https://arxiv.org/html/2503.22823v3#Thmproposition33)

## Complete hockey-stick contraction

`CompleteHockeyStickRefutation.refutes_monotonicity_and_orthogonal_reduction`
gives a binary measure-and-prepare channel with complete coefficient at most
$3/5$ at $\gamma=1$ and at least $9/10$ at $\gamma=2$. The orthogonal-input
complete coefficient is at most $3/5$ for every $\gamma\ge 1$. This answers
Remark 6 on $[1,\infty)$ and the complete-coefficient case of the first
question in §9. Both upper bounds quantify over all finite quantum references.
The lower bound uses two-dimensional input, output and reference systems.

Eriksson, *Common support and complete contraction with quantum side information*,
v3, §6.4, gives an earlier complete Umegaki ratio above its trace endpoint for
a different channel. Integrating the two ordered hockey-stick divergences
gives the qualitative failure of endpoint monotonicity as a consequence of
that earlier result. The Lean theorem gives an explicit rational witness at
$\gamma=2$ with no relative-entropy step. [Eriksson, v3](https://airr.science/papers/ARR-2026-564FZ70CSN83KACD/versions/v3/)

`CompleteHockeyStickBasisSupport.result` gives a sufficient condition for a
unit complete coefficient at every fixed $\gamma>1$. For a finite channel with
at least two computational basis states, intersect the supports of their
outputs. If the intersection is zero, equal-marginal witnesses approach
retention one with a reference of input dimension. The simplex uses Eriksson's
common-support construction in §6 with input blocks calibrated directly for
the fixed hockey-stick parameter. A fixed-parameter CQ saturation
statement also follows from Eriksson’s §§6.2–6.3 estimates. For $t>1$,
completing the square in the two active input coordinates gives
$E_t(\rho\Vert\sigma)\le4nt\beta/(t-1)$. His graph effect has
$p\sim4n\beta$ and $q=o(\beta)$, so $p-tq$ gives a limiting ratio
of at least $(t-1)/t$. For any fixed $\gamma>1$, mixing the first
input toward the second by weight $(\gamma-1)/(t-1)$ on the first
input preserves the ratio for $t\ge\gamma$. Sending $t$ to infinity
gives the saturation statement. [Eriksson, v3](https://airr.science/papers/ARR-2026-564FZ70CSN83KACD/versions/v3/)

`CompleteHockeyStickChoiSupport.result` proves unit complete contraction for
each fixed $\gamma>1$ when the normalized Choi support of a finite channel
contains no full reference factor over a nonzero output vector. A finite
family of reference-unitary translates of the Choi state has zero common
support. Computational-basis preparation of the corresponding Bell states
transfers the ratios from the fixed-parameter simplex theorem while
preserving the common reference marginal. Eriksson v3, Theorem 6.1, gives
the Umegaki criterion for finite classical-input channels and provides the
simplex mechanism used in the basis-support step.
[Eriksson, v3](https://airr.science/papers/ARR-2026-564FZ70CSN83KACD/versions/v3/)

The exhibited positive-weight bound in George, Hirche, Nuradha and Wilde,
*Quantum Doeblin Coefficients: Interpretations and Applications*, v3,
Proposition 31, gives an upper bound of $1-p$ for a channel with a
replacement component of weight $p$ at every $\gamma\ge 1$. Their §9.2
Question 1 concerns the bound using the Hermitian Doeblin coefficient.
[arXiv:2503.22823v3](https://arxiv.org/abs/2503.22823v3)

`CompleteHockeyStickChoiConverse.exists_replacement_of_choi_support`
constructs a pure replacement of weight $0<p<1$ and a finite CPTP residual
whenever the normalized Choi support contains every reference basis slice
over a common nonzero output vector. The construction bounds the Gram
matrix of slice preimages under the positive Choi square root, subtracts
the weighted replacement Choi matrix, and normalizes the positive residual.
Trace preservation gives Kraus completeness for the residual and hence
the channel decomposition on all input matrices.

`CompleteHockeyStickChoiConverse.coefficient_lt_one_of_choi_support`
applies Proposition 31's exhibited-weight bound for every $\gamma\ge 1$.
`CompleteHockeyStickChoiConverse.coefficient_lt_one_iff` combines this
implication with Choi support saturation. For every finite CPTP channel
with nonempty input and each fixed $\gamma>1$, the complete coefficient
is strictly below one exactly when the full reference slice condition holds.
Both branches use the static Choi matrix of the channel.

## Complete nonlinear hockey-stick curve

The fourth bullet of §9 proposes nonlinear strong data-processing inequalities
with reference systems. The ordinary curve in Nuradha, George and Hirche,
Eq. (4.1), maximizes output divergence under an input divergence budget.
The complete curve uses every finite reference and joint density pairs with
equal reference marginals. [arXiv:2512.16778v1](https://arxiv.org/abs/2512.16778v1)

`quadratic_loss_near_zero` fixes $\gamma>1$ and assumes that the Kraus products
span the input matrix algebra and the normalized Choi support contains no
full reference fiber over a nonzero output vector. For the complete curve
$F_\gamma$, there are $c,C,\delta>0$ with
$c a^2\le a-F_\gamma(a)\le C a^2$ for $0<a\le\delta$.

The span gives a matrix-unit lift bound independent of the reference dimension.
Ordered reference marginals of the two parts of the input difference give
purifications related by a contraction. Lifting that contraction and splitting
its overlap with an output effect bounds the output divergence at every finite
reference dimension. In the other direction, the Choi orbit gives a preparation
with zero common output support. Eriksson's simplex and graph effect
(§§6.2–6.3), calibrated at the fixed hockey-stick parameter, yield output
divergence at least $a/(1+D a)$ on one finite reference for all small budgets.
The curve estimate applies in this channel class near zero. [Eriksson, v3](https://airr.science/papers/ARR-2026-564FZ70CSN83KACD/versions/v3/)

## Faithful-divergence separation

The second bullet of §9, printed p. 72, asks:

> Can we find a concrete example such that η_D^c(N) < η_D^Δ(N) for some faithful divergence D? A particularly interesting case would be that of the relative entropy. Although it would be natural to conjecture that such an example exists, the unbounded reference systems make it difficult to confirm.

This is a separate question from the hockey-stick orthogonal reduction. The divergence is a nonnegative real-valued family on all finite quantum density-state pairs, faithful in the sense that it vanishes exactly on equal states, and monotone under every finite CPTP map, including maps between different dimensions. Both coefficient optimizations include every finite quantum reference. Complete ratios require equal reference marginals and positive input divergence; conditional ratios subtract the reference divergence and require a positive denominator. Empty admissible sets contribute coefficient zero.

`FaithfulConditionalGap.result` answers this existential affirmatively using squared trace distance and a binary measure-and-prepare CPTP channel with transition matrix $W=((3/4,1/4),(1/4,3/4))$. It proves

$$
\eta^c_D(N)\le\frac14<\frac5{12}\le\eta^\Delta_D(N).
$$

The uniform complete bound includes arbitrary finite quantum references, including off-diagonal reference blocks. The conditional witness consists of actual density states on $\mathrm{Fin}\,3\times\mathrm{Fin}\,2$. The squared trace-distance result applies without a reference cutoff and establishes the displayed coefficient bounds. The [problem dossier](../../Problems/hirche-george-nuradha-wilde-2026-faithful-conditional-gap.md) gives the construction, quantifiers and audit boundary.

### Relative entropy on the finite support branch

`UmegakiChannelSupportedExtension.conditionalCoefficient_eq_completeCoefficient`
rules out the relative-entropy instance of the strict separation in the second
bullet of §9. For each finite CPTP channel, the complete and conditional
Umegaki coefficients of Definition 2, Eqs. (2.13) and (2.14), coincide on the
finite support branch with the strictly positive finite denominators of Remark
2. Both coefficients range over all finite reference dimensions and arbitrary
joint density states satisfying the respective conditions. Support containment
of the joint input pair makes the joint divergence finite. Amplified and erasure
data processing carry containment to the joint output and the marginal
pairs. Trace preservation identifies the output reference marginals with the
input reference marginals.

The companion metric result proves
$$
c_0 = \eta^c_{D}(N) = \eta^\Delta_{D}(N) = \sup_{t\in[0,1]} c_t,
\qquad 0 \le c_t \le \eta^c_D(N) \quad (t\in[0,1]),
$$
where $D$ denotes Umegaki relative entropy. At each $t$, the metric ratios use
faithful joint input bases and complex directions of zero partial trace with
positive input inverse form. At the actual channel output the direction belongs
to the range of the corresponding arithmetic operator, so the numerator is
the real Hilbert–Schmidt pairing against its supported Moore–Penrose preimage.
The supremum over the interval is attained at $t=0$.

## Heralded exact recovery from the Bell kernel

For input dimension $d\ge2$, let $P$ be the normalized Bell projector and
let $Q$ project onto the kernel of $\operatorname{amp}_N(I-P)$.
`HeraldedRecoveryUpperBound` constructs a completely positive,
trace-nonincreasing operation from the columns of $Q$. Its composition
with $N$ is $p\,\mathrm{id}$ on all matrices with
$p=\operatorname{Re}\operatorname{Tr}(Q\operatorname{amp}_N(P))/d^2$.
The Bell kernel limit gives orthogonal density pairs on $d+1$ reference
coordinates with positive input gaps and ratios below $d^2p+\varepsilon$
for every $\varepsilon>0$. Thus the conditional expansion infimum is at
most $d^2$ times the optimal heralded exact recovery probability.

Bény and Oreshkov's postprocessing-order duality gives the related
replacement-weight characterization on the complementary channel by
complementing an erasure channel. The quantitative bound here concerns
the conditional expansion coefficient of Eq. (2.42).
[Eq. (2.42)](https://arxiv.org/html/2608.27171v1#S2.EGx43) ·
[Bény and Oreshkov, Theorem 2](https://arxiv.org/abs/1103.0649v3)

`heralded_recovery_coefficient_comparison` bounds the conditional expansion
coefficient $\eta$ between $p_{\rm rec}$ and $d^2p_{\rm rec}$, where
$p_{\rm rec}$ is the supremum of success probabilities for finite Kraus
operations whose composition with $N$ is $p\,\mathrm{id}$ on every input
matrix. The lower bound controls the positive trace on the success and
failure branches for every finite reference. The comparison holds for
every hockey-stick parameter $\gamma\ge1$, including trace distance at
$\gamma=1$, and also for the orthogonally restricted ratio set. In particular,
the output retains a uniformly positive fraction of the conditional
contrast exactly when it admits a heralded exact recovery with positive
success probability. This characterizes recoverability from the channel
output and its success flag in the finite-dimensional model.

## Sharpness of the dimension-square factor

`sharp_factor_witness` proves that, for every finite input dimension $d\ge2$
and real $C<d^2$, there is an $a\in(0,1)$ and a channel $N$ given by the
normalized filter action with $G=aP+b(I-P)$, where $P$ is the normalized
Bell projector and $b=(d^2-a)/(d^2-1)$. This is the complementary
depolarizing filter of Datta and Holevo, *Complementarity and additivity
for depolarizing channels*, arXiv:quant-ph/0510145, §3, Eqs. (11) and (16).
Every finite exact heralded Kraus recovery of this channel has weight
$p\le a$, and every admissible conditional ratio is bounded below by
$h=a(d^2-a)/(1+(d^2-2)a)$. The parameter $a$ is chosen so that $Ca<h$.
The theorem gives strict inequalities $Ca<\eta$ for the orthogonal
trace-distance infimum and every full hockey-stick infimum at $\gamma\ge1$,
over arbitrary finite references. For $C\ge0$, $p_{\rm rec}\le a$ implies
$Cp_{\rm rec}\le Ca<\eta$, establishing the sharpness of $d^2$ in the universal
comparison. For $C<0$ the positive infimum also exceeds $Cp_{\rm rec}$.
The sharpness argument applies the known filter family to the conditional
expansion coefficient of Hirche, George, Nuradha and Wilde, Eq. (2.42).
The related recovery duality is due to Bény and Oreshkov, Theorem 2.

[Datta and Holevo, §3, Eqs. (11), (16)](https://arxiv.org/abs/quant-ph/0510145) ·
[Hirche, George, Nuradha and Wilde, Eq. (2.42)](https://arxiv.org/html/2608.27171v1#S2.EGx43) ·
[Bény and Oreshkov, Theorem 2](https://arxiv.org/abs/1103.0649v3)

## Bell-kernel upper bound for normalized filters

Let $N_G(X)=G^{1/2}(X\otimes I_E/e)G^{1/2}$, where $G>0$ on
$A\otimes E$, $d=\dim A\ge2$, $e=\dim E>0$, and
$\operatorname{Tr}_E(G)/e=I_A$. Set $M=\operatorname{Tr}_A(G^{-1})/d$.
The theorem `filtered_channel_bell_upper_bound` bounds the conditional
expansion infimum above by $\operatorname{Tr}(M^{-1})/e$ for every
$\gamma\ge1$, with the same bound on orthogonally restricted ratios.
It evaluates the filtered Bell output on the kernel projection of the
filtered Bell complement and uses the padded Bell pairs. The inverse
input marginal $L=\operatorname{Tr}_E(G^{-1})/e$ supplies the lower bound
$1/\lVert L\rVert_\infty$ from the harmonic congruence estimate.

`compressed_filter_ratios_subset` proves that every admissible ratio for
the compression of $G$ to an isometric input subspace also occurs for
the full channel. `threeByTwo_strict_bell_bound` uses a diagonal filter
with rows $(1/2,3/2)$, $(3/2,1/2)$, and $(1,1)$. The inverse input
marginal gives the lower bound $3/4$. Compression to the first two
input coordinates gives the matching upper bound $3/4$. The Bell upper
bound for the full input is $9/11$, strictly greater than the actual
conditional trace-distance expansion coefficient.

The coefficient is the finite-reference infimum of Definition 3,
Eq. (2.42), in Hirche, George, Nuradha and Wilde.
[Eq. (2.42)](https://arxiv.org/html/2608.27171v1#S2.EGx43)

## Exact Datta–Holevo filter benchmark

For finite input dimension $d\ge2$ and $0<a<1$, let $P$ be the normalized
Bell projector, $b=(d^2-a)/(d^2-1)$ and $G=aP+b(I-P)$. This is the
complementary depolarizing filter of Datta and Holevo, arXiv:quant-ph/0510145,
§3, Eqs. (11) and (16). For any channel with action
$N(X)=G^{1/2}(X\otimes I/d)G^{1/2}$,
`DattaHolevoExactBenchmark.sharp_family_expansion_eq` proves that the
finite-reference conditional expansion infimum of Eq. (2.42) equals
$\operatorname{harmonicParameter}(d,a)=a(d^2-a)/(1+(d^2-2)a)$ for every
$\gamma\ge1$ and both orthogonality flags. Factor-swap symmetry identifies
the inverse marginals, making the filter lower bound and Bell-kernel upper
bound equal. The companion theorems `sharp_family_recovery_attains` and
`sharp_family_recovery_sup_eq` prove that the optimal finite exact heralded
Kraus recovery probability equals $a$ and is attained by the inverse-filter
coordinate slices with effect $aG^{-1}\le I$. The related complementary-channel
replacement-weight characterization follows from Bény and Oreshkov's
postprocessing duality, Theorem 2.

[Datta and Holevo, §3, Eqs. (11), (16)](https://arxiv.org/abs/quant-ph/0510145) ·
[Hirche, George, Nuradha and Wilde, Eq. (2.42)](https://arxiv.org/html/2608.27171v1#S2.EGx43) ·
[Bény and Oreshkov, Theorem 2](https://arxiv.org/abs/1103.0649v3)

## Exact conditional relative-entropy contraction for binary classical inputs

Let \(N\) measure a binary input in a fixed basis and then apply
a classical channel with output laws \(a_y=N(y\mid0)\) and
\(b_y=N(y\mid1)\). For Umegaki relative entropy the complete
and conditional contraction coefficients both equal the
unassisted classical KL coefficient
\[
 \sup_{0<s<1}s(1-s)\sum_y
 \frac{(a_y-b_y)^2}{a_y s+b_y(1-s)}.
\]
The sum omits output symbols of zero probability under both
laws. The result includes every finite quantum reference and
arbitrary unequal reference marginals. In particular the binary
symmetric channel with crossover probability \(p\) has both
coefficients equal to \((1-2p)^2\). The repository already proves equality of the two quantum
coefficients for finite CPTP channels on the supported finite branch.
The formula here identifies their common value on this binary-input
family with the classical KL coefficient.
[Existing general equality](../../Blueprint/D5/S3/Quantum/Divergence/UmegakiChannelSupportedExtension.md)
· [Classical coefficient](https://arxiv.org/html/1508.06025#A2)
[Definitions and open question](https://arxiv.org/abs/2608.27171v1)

After dephasing, let \(A_i,B_i\) be the two input block pairs on
the reference system. In the integral representation of the
relative entropy, put \(C_i=L_{B_i}+uR_{A_i}\) and regard
\(x_i=A_i\) as a Hilbert–Schmidt vector. For
\(C=C_0+C_1\) and \(x=x_0+x_1\), the defect of the quadratic
perspective is exactly
\[
 \sum_i \langle r_i,C_i^{-1}r_i\rangle,\qquad
 r_i=x_i-C_i C^{-1}x.
\]
The two input residuals are opposite and the output residual
at \(y\) is \((a_y-b_y)r_0\). After conjugating by \(C^{-1/2}\),
both defects are quadratic forms in functions of the single
operator \(T=C^{-1/2}C_0C^{-1/2}\). Their scalar symbol ratio
at \(s\in(0,1)\) is the expression in the supremum above.
Functional calculus and integration give the upper bound.
Simultaneous full-rank regularization handles finite-entropy
boundary pairs. Binary perturbations about \((s,1-s)\) with a
trivial reference give the matching lower bound.
[Complete proof and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1172)

## Sharp contraction of the q-ary symmetric channel

Eriksson proves the complete coefficient in v3, Lemma 2.1 and Theorem 3.1. Gu and Polyanskiy prove the classical value in Proposition 38. Request #1444 gives the conditional-information equivalence and the phase transfer to pure records. The calculation below records a direct pinching derivation and a rare-label witness for the resulting formula. [Eriksson v3](https://airr.science/papers/ARR-2026-564FZ70CSN83KACD/versions/v3/) · [Gu–Polyanskiy](https://arxiv.org/html/2005.05444v2#Thmproposition38) · [Phase transfer](https://github.com/the-omega-institute/trureturing-requests/issues/1444)

For \\(q\ge 2\\) and \\(-1/(q-1)\le z\le 1\\), let \\(T_z\\) be the classical
channel whose transition matrix is \\(zI+(1-z)J/q\\). The exact
conditional Umegaki coefficient with arbitrary finite quantum references and
the complete coefficient both equal
\\[
 \eta_q(z)=\frac{(q-1)z^2}{1+(q-2)z}.
\\]
The unassisted KL coefficient is \\(qz^2/[2+(q-2)z]\\). Thus the two values
separate for \\(q\ge 3\\) and \\(z\notin\{0,1\}\\). For \\(q=3,z=1/2\\) they are
\\(1/3\\) and \\(3/10\\), respectively. At the channel that excludes the input
symbol, \\(z=-1/(q-1)\\), they are \\(1\\) and \\(1/(q-1)\\).

The quadratic perspective on the classical blocks has residuals whose sum
vanishes. With normalized block effects \\(Y_i\\) summing to the identity,
the residuals lie in the kernel of the row coisometry \\([\sqrt{Y_i}]\\).
Write \\(K\\) for the projection onto that kernel and
\\(H=\bigoplus_i Y_i\\). Block pinching gives \\(H\preceq I-K/q\\).
The scalar case improves this to \\(H\preceq I-K/2\\) by expanding the
quadratic form of \\(K\\) into the squared two-coordinate differences.
Resolvent order and the perspective integral give the two upper bounds
for both signs of \\(z\\). An infinitesimal two-symbol perturbation
attains the classical bound in the limit.

Use a pure record with Gram matrix \\((1-z)I+zJ\\) for the matching quantum
witness. Give one label probability \\(\varepsilon\\), and keep the conditional
law of the other labels uniform. The squared projection of the rare ray
onto their span is \\(\eta_q(z)\\). The new small eigenvalue contributes
\\((1-\eta_q(z))\varepsilon\log(1/\varepsilon)+O(\varepsilon)\\) to the Holevo
information about the rare-label event. Cyclic Fourier phase conditioning
takes the complementary information loss to the symmetric channel
contraction. It also proves that \\(1-\eta_q(z)\\) is the sharp universal
full-label erasure reveal rate of this pure record for conditional mutual
information comparisons. The supported Umegaki equality theorem identifies
the resulting conditional contraction coefficient with the complete one.
[Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1172#issuecomment-7459489067)

## Exact conditional contraction for finite additive noise

For an additive noise law \\(\nu\\) on a group of \\(q\\) symbols, the
conditional and complete Umegaki coefficients are
\\[
  1-\frac{q^2}{\sum_g 1/\nu(g)}.
\\]
The coefficient is one if the law has a zero. For a finite abelian group,
the complementary quantity is the sharp full-label erasure reveal rate
of its Fourier pure record. It is the harmonic mean of its Gram
eigenvalues \\(q\nu(g)\\). The law \\((1/2,1/3,1/6)\\) on three symbols
gives contraction \\(2/11\\) and retention \\(9/11\\).

For a positive stochastic matrix with \\(m\\) input and \\(k\\) output symbols,
the argument also gives exactly \\(1-k^2/C\\) if the column sums of
reciprocals all equal \\(C\\) and the row sums of reciprocals all agree.
On the kernel of the row coisometry, the part of each perspective term
lost by the channel is the inverse of a compressed diagonal inverse.
The sum is bounded by operator convexity of inversion. A regular
simplex supplies equality in the limiting variational problem.
Eriksson's cyclic harmonic cancellation supplies the additive upper
bound, and the project calculation gives the matching evaluation for
arbitrary additive laws. [Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1444#issuecomment-7459729230)
