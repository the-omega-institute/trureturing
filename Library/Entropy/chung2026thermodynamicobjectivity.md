---
bibkey: chung2026thermodynamicobjectivity
authors: Wonyong Chung
year: 2026
title: The thermodynamic budget of objectivity
doi: null
url: https://arxiv.org/abs/2611.34909v1
claim: "Section VIII derives the independent-register writing speed limit and asks for its analogue under collective register permutations."
strata_touched:
  - D5/S3/Quantum/Information/RecordWriting/TwoRegister
  - D5/S3/Quantum/Information/RecordWriting/TwoRegisterInformation
  - D5/S3/Quantum/Information/RecordWriting/LocalBathWeakRecording
  - D5/S3/Quantum/Information/RecordWriting/SharpThreeRecordCost
license: citation-only
triage: anchor
---

# The thermodynamic budget of objectivity

At the zero-gap benchmark the registers start uniform and independent in
both event branches. Chung states the entropy-production–activity bound
$\Sigma A \ge R^2(1-2e_*)^2/2$ in Eq. (7) for scheduled local baths and
single-register permutations. Its parameter
$e_*=H_2^{-1}(\delta)$ is the Bayes error for a symmetric binary readout at
deficit $\delta$. The proof uses the classical bath
current bound cited there as references [57] and [58]. The closing paragraph
poses a collective extension and describes how a
three-register permutation can improve on the independent-register bound.

The repository's two-register argument uses the range of the four joint
probability masses. This range is preserved by every joint permutation.
Independent local relaxation constrains its growth through the two
single-register biases and the signed parity moment. The finite-protocol
inequality bounds the sum of marginal Bayes contrasts by the sum of the
two branch bath variations.

For a uniform event, Section II specifies objectivity through the mutual
information of each record. At fixed mean absolute bias a symmetric
readout can have less information than an asymmetric one. For two
registers, the sharp threshold for each output at mean bath variation
$t\in[0,1]$ is the binary
Jensen–Shannon information of conditional probabilities
$\min(1,1/2+t)$ and $\min(1,1/2+t)-t$. The optimizing protocol can use
the event as control for a joint swap and complement. This extends the
gate class of Eq. (7). The repository theorem concerns the finite
classical protocol. The cost in each branch is the sum of joint endpoint
total variations across local bath steps. Reversible gates carry zero charge.

The finite local-bath bound for an arbitrary binary cube allows joint
permutations chosen by the event. Each bath step uses common two-state
rates over the spectator configurations. For $R$ designated bits, each
with decoding error at most $(1-m)/2$, let $C$ be the product of the
branch-averaged transition activity and certified edge charge. Define
$q=2^N\sqrt{2C}$ for $N$ total registers. The finite protocol satisfies
$C\ge (Rm^2/2)(1-q)/(1+q)$. The local current bound and orthogonality
of the coordinate signs yield a lower coefficient of $R/2$ as
$m\to0$ at fixed $N$. The general sharp collective cost remains open.

The finite theorem assumes $2j_e^2\le a_e\sigma_e$ with nonnegative
edge charge $\sigma_e$. For matched flux support, the source proves
this using the logarithmic charge $j_e\log(f_e/g_e)$, evaluated at the
input law of the step. This is the discrete time-reversed entropy
production of Lee, Lee and Park. It equals time-backward entropy
production plus $D(p_{\mathrm{out}}\Vert p_{\mathrm{in}})$ for a
finite step. Activity in the finite model is the expected number of
transitions in that step. Chung's continuous-time accounting integrates
the entropy-production rate and counts microscopic bath jumps.
[Lee, Lee and Park, Sec. II](https://arxiv.org/html/2406.17966v2#S2).

## A lower bound for an arbitrary number of stages

Fix \(N\ge R\ge2\) registers, with \(R\) designated readout bits. Allow
event-dependent joint permutations and shared-rate one-bit baths in each
of the two equiprobable branches. Let \(m\) be the required Bayes contrast
at every designated bit, \(C\) the product of the branch-averaged
activity and charge, and \(\alpha_R=\mathbb E|\sum_{i=1}^R Z_i|/\sqrt R\)
for independent uniform signs \(Z_i\). The weak-recording bound is
\[
 \liminf_{m\downarrow0}\inf_{\mathrm{protocols}} C/m^2
 \ \ge\ \frac{R}{1+\alpha_R^2}.
\]
It holds for the finite edge-certificate model and for the scheduled
continuous bath model with integrated physical activity and entropy
production. The number of unread ancillary bits is fixed as \(m\) goes
to zero, and the stage count is unrestricted. For four records
\(\alpha_4=3/4\), which gives \(64/25\). For individual accessible
information \(\eta\) in nats the four-record lower coefficient for
\(C/\eta\) is \(128/25\), by the same near-uniform Jensen–Shannon
conversion. [Full proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1498#issuecomment-7639226585)

In the normalized RMS inner product, let \(W\) be the signed sum of the
readout bits divided by \(\sqrt R\). The signs orient the observed
contrasts. Every transported bath orientation \(s\) is a balanced
unit sign with \(|\langle W,s\rangle|\le\alpha_R\). For
\(\Pi=I-ss^{\mathsf T}\) and \(k=(1+\alpha_R^2)/2\), weighted
Cauchy–Schwarz gives
\[
 -kI\le WW^{\mathsf T}-k\Pi\le kI.
\]
Let the centered-log displacement of a finite step be
\(v=us-rQz+e\), with \(Qs=0\), \(Q\) an orthogonal projection,
\(r\in[0,2]\), and \(\|e\|\le\delta\|v\|\). For \(v_0=us-rQz\),
the midpoint pairing is
\[
 \langle z+v_0/2,\Pi v_0\rangle=-r(1-r/2)\|Qz\|^2\le0.
\]
The bound controls the increase of \(\langle W,z\rangle^2\) by
\(k(1+\delta)^2\) times the increase of squared cumulative path length.
The continuous calculation uses
\(\langle z,\Pi\dot z\rangle=-r\|Qz\|^2+\langle z,\Pi e\rangle\)
and integration. The current certificate bounds the total RMS length
across both branches by \((1+o(1))\sqrt{8C}\), with \(\delta=o(1)\)
as the two laws approach uniform at fixed \(N\). The signed final contrast
has size at least \(2\sqrt R\,m\). Combining these estimates yields the
bound and identifies where shared bath rates enter the cost calculation.

## Sharp weak recording with three binary registers

Consider three zero-gap registers, a uniform binary event, and a
uniform register law in each event branch before writing. Each bath
acts on one bit with common upward and downward rates across its four
spectator configurations. Its two event branches may use different
schedules. Reversible permutations may act on all three registers.
Let $C$ be the product of branch-averaged certified charge and
branch-averaged transition activity. Each edge certificate obeys
$2j^2\le a\sigma$ for current $j$, activity $a$, and charge $\sigma$. If every bit is to distinguish the
event with Bayes error at most $(1-m)/2$, the infimum of $C/m^2$ tends to
$2$ as $m$ decreases to zero. For an individual-accessible-information
threshold $\eta$ in nats, the corresponding weak-information coefficient
is $4$ for $C/\eta$. This three-register result addresses the collective
extension at the end of Section VIII. [Original open question](https://arxiv.org/html/2611.34909v1#S8.p6.1)

The proof uses the convex hull of the 70 balanced sign vectors and 56
ordered coordinate spikes $2(e_i-e_j)$ on the eight joint configurations.
They are the doubled $E_8$ roots in the zero-sum hyperplane. A pairing of
bath endpoints and reflection in the shared sign preserve that hull.
The largest support in the sum of the three signed readouts is $3/2$ in
the uniform inner product. The centered logarithm of the relative
density turns a bath step into such a contraction plus a shared-sign
injection. The error is controlled by the actual bath displacement,
with a factor tending to zero as the protocol approaches the uniform
law. This keeps the bound uniform over the number of bath steps.

A common reversible swap of 011 and 100 after a single-bit pump sends
the pumped sign to the majority sign. An event-controlled sign flip
can select the two conditional laws. The swap is the usual three-bit
reversible compression. For input-affinity entropy production in the
finite step, the resulting cost is
$(m/2)\log((1+2m)/(1-2m))$. A continuous constant-flux schedule achieves
the same cost with integrated jump activity. In the continuous model,
differentiating the centered-log comparison along each scheduled bath
interval gives the homogeneous propagator $I-(1-e^{-\int r})Q$, where
$r$ is the sum of the two rates and $Q$ projects onto centered odd pair
values. This map preserves the same convex hull. Variation of constants
bounds the integrated error by the bath displacement length, and the
integral flux inequality gives the same weak-recording lower coefficient.
This continuous-time argument uses instantaneous physical fluxes. The
finite log-affinity convention evaluates them at the input law of each
step, with both directional fluxes positive or both zero. [Fernandez et al., Appendix D](https://arxiv.org/html/quant-ph/0401135#A4) · [Lee, Lee and Park, Section II](https://arxiv.org/html/2406.17966v2#S2)

The threshold conversion uses binary Jensen–Shannon information. When
the two Bernoulli laws lie in the tube from $(1-\beta)/2$ to $(1+\beta)/2$,
their information lies between $m_i^2/2$ and $m_i^2/[2(1-\beta^2)]$,
where $m_i$ is their contrast. This converts the weak-contrast coefficient
to the one for accessible information. More registers, additional
unread ancillary registers, finite-deficit optima and coherent bath
control remain open. [Section II](https://arxiv.org/html/2611.34909v1#S2)

### Record channel interpretation

For the majority construction, write $M(z)\in\{-1,1\}$ for the majority
of the three signs. The conditional laws are
$p_\pm(z)=(1\pm2mM(z))/8$. If the two environment records are chosen to
have the square roots of these masses as their real amplitudes, the
record overlap is $\sum_z\sqrt{p_+(z)p_-(z)}=\sqrt{1-4m^2}$.
A single-bit marginal has the corresponding classical overlap
$\sqrt{1-m^2}$. The `EnvironmentRecords` channel formula gives the first
factor as the coherence multiplier for this chosen controlled record
isometry. The square-root amplitudes specify an additional coherent
preparation. The bath model determines the classical conditional laws
and their activity–dissipation budget.

This is a finite apparatus model for Wheeler's yes-or-no questions and
an example of a cost for writing a prescribed local readout. AURIC's
finite-horizon Shannon rate counts the classes of an actual record law.
Calculating a thermodynamic cost for that instrument requires its own
bath and control assumptions. [Wheeler, §19.2](../Observer/wheeler1999informationphysics.md) · [AURIC record rate](../Observer/auricfib2026recordshannonrate.md)

## Verified locator

Source: https://arxiv.org/abs/2611.34909v1

[arXiv:2611.34909v1, Section VIII and Eq. (7)](https://arxiv.org/html/2611.34909v1#S8).
[Section II gives the mutual-information criterion](https://arxiv.org/html/2611.34909v1#S2).
