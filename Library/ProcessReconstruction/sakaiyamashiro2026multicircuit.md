---
bibkey: sakaiyamashiro2026multicircuit
authors: Ryo Sakai and Yu Yamashiro
year: 2026
title: "Multi-circuit learning of a differentiable noise model and its identifiability from Fisher information"
doi: 10.48550/arXiv.2612.06305
url: https://arxiv.org/abs/2612.06305v1
claim: "Sections II-A and III-C describe a local gate and idle noise model and report a remaining direction in the numerical Fisher kernel for the endpoint qubit of a ten-qubit circuit ensemble."
strata_touched:
  - D5/S3/Quantum/Tomography/InformationalCompletenessEquivalence
license: citation-only
triage: anchor
---

# Equal-depth identification of gate and idle noise

Fix the spectator history in a sequence of locally uncoupled
single-qubit moments. For the target, let $D$ denote an idle moment
and $G R$ a noisy gate moment for an ideal rotation $R$. In the
source model $G=DN$ for the gate-specific noise $N$. Write their
linear Bloch blocks as $B,A$ and translations as $d,g$, respectively.
Moving the fixed spectator maps into the boundaries gives a common
affine-transfer tester. Its translation coefficient is a vector $b$.
The tester can come from correlated preparation and readout.
[Source §§II-A and III-C](https://arxiv.org/html/2612.06305v1)

## Sharp moment depth

Among twelve native rotations, take the four proper diagonal sign
rotations and their translates by cyclic permutations. Their
average on the Bloch linear block is zero. The corresponding
noisy gate average $P$ has translation $g$ and zero linear block.
The signed average $F_{ij}$ has zero trace and translation and
linear block $A E_{ij}$. These averages are linear combinations
of the physical probabilities at the same circuit depth.

Use $S=P$ or $S=DP$ to produce a fixed Bloch translation $v$.
Early padding by $P$ preserves the formal product. If $p$ is the
common tester and $s=p(F_{il}S)$, then
$$
s=(b^\mathsf{T}A)_i v_l,\qquad
p(F_{ij} F_{kl} S)=s A_{jk},\qquad
p(F_{ij} D F_{kl} S)=s (BA)_{jk}.
$$
At an invertible $A$, a nonzero $b$ and at least one nonzero
translation guarantee a nonzero $s$ for one anchor. Ratios
recover $A,B$ at common depth five. The translations are
determined up to a common scalar. With invertible $D$, this
also recovers $N$ up to the same trace-preserving similarity.
If $g\ne0$, the linear blocks can use the anchor $P$ at depth
four. Varying unknown correlated boundaries cannot mask a
tangent that changes $A$ or $B$ in these records.

With mandatory endpoint gates, the worst-case depths five and
four are sharp. On a maximally mixed target the shallower record
sees $B$ only through $Bd$ if $g=0$, or through $Bg+d$ if $g\ne0$.
A small perturbation of $B$ annihilating the corresponding vector
preserves all shallower output states. Strictly positive Choi
matrices allow the perturbation within the CPTP model. When
the signed pivot has magnitude at least $\tau$ and the least
singular value of $A$ is $\sigma>0$, uniform probability error
$\epsilon\le\tau\sigma/24$ bounds the two matrix errors by
$12\epsilon/\tau$ and $48\epsilon/(\tau\sigma)$ in operator norm.
[Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1698)

## Nominal Willow Pink calibration

The published nominal model uses a 25 ns single-qubit moment.
At a pinned Cirq calibration, all 105 calibrated sites have finite
positive $T_1$, nonzero readout contrast and an invertible gate and
idle linear block. The fixed-depth four construction applies to
the zero-heating thermal model with unital gate-specific depolarization.
These conditions concern the calibrated model. Testing the paper's
specific numerical Fisher direction requires its circuit record.
[Source §III-C](https://arxiv.org/html/2612.06305v1) · [Pinned calibration](https://github.com/quantumlib/Cirq/blob/361672fe5be0f88d84728ac84afc4f0c77be166e/cirq-google/cirq_google/devices/calibrations/willow_pink_d7v1-2024_08_16_calibration.json)

## Singular gates and a hidden thermal parameter

The finite record also covers singular $A$ when $b^\top A\ne0$
and at least one translation is nonzero. Put $h=d+(B-I)g$.
The reachable affine space is $g+W$, with
$$
W=\operatorname{span}_{j\ge0}B^j(\operatorname{im}A+\operatorname{span}\{h\}).
$$
Take anchors $S_r=D^rP$ with translations $v_r$. Signed matrix
moments retrieve powers $B^e A$, and consecutive vector moments
recover $B^r h$ up to a common scale using
$v_{r+1}-v_r=B^r h$. The signed intermediate output has zero
trace, so the affine drift cancels in the matrix moments.
Six layers recover $A,W,B|_W$ and $g,h$ modulo the translation
scale. A strict CPTP rank-one gate gives a matching obstruction
to five layers even for full $W$.

For $K|_W=0$, perturbing $(B,d)$ to $(B+K,d-Kg)$ preserves
the idle on $g+W$ and all complete target maps with mandatory
endpoint gates. The observation fiber can contain distinct
thermal operations. A resonant Gibbs ancilla yields a fixed
population contraction $r$ about the Gibbs Bloch coordinate $z$.
A degenerate Gibbs ancilla gives an additional coherence multiplier
$\lambda$. Rank-one dephased gates confine the circuit response to
the Gibbs axis, so all scheduled circuits have the same outcomes
as $\lambda$ varies. For the idle on a separate coherent input
with Bloch vector $(x,0,z)$, the populations stay fixed and the
output entropy is
$h_2((1+\sqrt{z^2+r\lambda^2 x^2})/2)$. The corresponding loss of
free energy varies strictly with $\lambda$ at fixed Hamiltonian
and bath temperature.
[Proofs and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1698#issuecomment-7452156151)

## Variable depth with a randomized spectator suffix

When the target and spectators factor during the probe, independently
mixing the spectator Pauli controls in one final short moment makes
their final state fixed. This gives a common effective target
preparation and binary effect across different probe lengths even
when the original preparation and readout are correlated. Each
spectator's noise after the control must be shared across the
randomization. A spectator pulse supplies the same timing class
for the target's idle-only slot.

For invertible \(A,B\) and nonzero target preparation and readout
vectors, the one-, two-, and three-moment schedules \(GR\),
\(GR_2GR_1\), and \(GR_2DGR_1\) recover both linear blocks and
their translations up to the common Bloch scale. The twelve
rotations give 300 target schedules. Contract the two-rotation
coefficients against the one-rotation coefficient to extract \(A\)
and \(BA\). The singular values of the reconstructed blocks and
the size of the one-rotation coefficient control conditioning.
The spectator randomization takes one extra physical moment
when there is no pre-existing fixed local preparation and effect.

With \(G\) and both boundaries fixed, the depth-two record
determines only \(d+Br\) and \(b^\mathsf{T}B\). The exact residual
fiber \((B+K,d-Kr)\) with \(b^\mathsf{T}K=0\) has dimension six
in the strict CPTP interior. This gives a worst-case lower bound
of three probe moments. For the depth-three family the mean
squared slope along a pure gate–idle exchange has the two terms
\(\|u\|^2\|\dot d+\dot B g\|^2/3\) and
\(\|u\|^2\|r\|^2\|\dot B A\|_F^2/9\), where \(u=A^\mathsf T b\).
Its positivity yields an explicit Fisher bound under balanced
shots. The paper's endpoint sensitivity still requires the
actual circuit data. [Derivation and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1698#issuecomment-7456479192)

A purely correlated record can miss the split at every depth.
The state \((I+r_0 Z\otimes Z)/4\) and a parity effect
on \(Z\otimes Z\) observe only a linear-block entry of the target
map. Idle and gate-specific channels with respective affine
parts \((v,I_3/2)\) and \((-2v,I_3/2)\) give the same active
map for each small \(v\), and every word has the same linear
block. The ratio of two nonzero translation coordinates can
change on this fiber while remaining invariant under the scalar
similarity. Averaging the spectator to a fixed state gives
a blind local test in this example.
