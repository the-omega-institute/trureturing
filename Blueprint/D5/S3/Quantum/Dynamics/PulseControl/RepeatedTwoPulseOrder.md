# Chapter 11.3 · Repeated pulse orders

## Abstract

Sharp Bloch-sphere comparison, recurrence, and horizon range for repeated orders of two pulses.

**Theorem 1.1 (Sharp chord and agreement of the repeated orders).**

$$\begin{aligned}0 \leq \tau \leq 1\\\land \Re C = 1-2\tau\\\land \Vert w \Vert^{2} = 4\tau(1-\tau)\\\land (C = 1 \iff \tau = 0)\\\land (C = -1 \iff \tau = 1)\\\land (\exists x \in U, d(x) = F)\\\land (\forall x \in U, d(x) = 4(\Vert w \Vert^{2}-(w \cdot x)^{2}) \land d(x) \leq F \land (d(x) = F \iff w \cdot x = 0) \land (d(x) = 0 \iff w = 0 \lor x = z \lor x = -z))\\\land ((\forall x \in U, E(x)) \iff \tau = 0 \lor \tau = 1)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder.repeated_order_geometry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose pure unit axes u and v, real pulse areas α and β, and a natural horizon n. Let A and B be the two Hamilton pulse lifts, P = BA and Q = AB. Write Pₙ = Pⁿ, Qₙ = Qⁿ, C = P̄ₙQₙ, w = Im C and τ = ‖Qₙ − Pₙ‖²/4. Let U be the sphere of pure unit probes. The function d(x) is the squared distance between QₙxQ̄ₙ and PₙxP̄ₙ. In the formula, F = 16τ(1 − τ), z = w/‖w‖ with totalized division, and E(x) means equality of the conjugated outputs.

The auxiliary unit lift Bₙ = PₙĀ satisfies BₙA = Pₙ and ABₙ = Qₙ. The second identity follows by raising the intertwining relation AP = QA to the corresponding powers on each side of A. Polar form realizes Bₙ as one pulse, so the sharp one-round comparison applies. Unit-pair polarization identifies its parameter as τ. The attaining probe forces agreement on the entire sphere to occur precisely at the two roots of F. The signs C = 1 and C = −1 give the same conjugation on the sphere.

令 P、Q 为两种单轮次序的单位四元数提升，C = P̄ₙQₙ，τ 为两幂之差的模平方的四分之一。构造 Bₙ = PₙĀ，由 AP = QA 得到 BₙA = Pₙ 及 ABₙ = Qₙ。用极分解将 Bₙ 写为一次脉冲，即可应用单轮尖锐弦长公式。单位纯探针垂直于 Im C 时达到最大值，全部探针重合当且仅当 τ 为 0 或 1。

**Theorem 1.2 (Common scalar and noncentral phase law).**

$$\begin{aligned}\Re Q = a\\\land a = c_{\alpha}c_{\beta}-s_{\alpha}s_{\beta}(u \cdot v)\\\land -1 \leq a \leq 1\\\land 0 \leq t \leq 1-a^{2}\\\land ((a = -1 \lor a = 1) \implies P = Q \land \tau = 0)\\\land (-1 < a < 1 \implies \tau = \frac{t}{1-a^{2}} \sin^{2}(n \operatorname{arccos}(a)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder.repeated_order_phase` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the same lifts and pure unit axes. Write a = Re P, τ = ‖Qⁿ − Pⁿ‖²/4 and let t be the one-round order parameter. Abbreviate the cosine and sine of each half-angle by c and s with the corresponding area subscript. The dot product is the Euclidean one on the imaginary coordinates.

Unit-pair polarization gives ‖Q − P‖² = 4t. The parallelogram identity on the imaginary parts gives 4t + ‖Im P + Im Q‖² = 4(1 − a²), including a = ±1. Both unit lifts have polar angle arccos a. De Moivre's formula cancels the two identical scalar power terms and scales their difference by sin(n arccos a)/sin(arccos a) when −1 < a < 1. At horizon zero both powers are the unit lift.

两个提升具有相同实部 a，虚部和与虚部差满足平行四边形恒等式，故 0 ≤ t ≤ 1 − a²。若 a = ±1，则 P = Q，任意轮数的输出相同。若 −1 < a < 1，则两幂的实部相消，虚部之差按 sin(nθ)/sin θ 缩放，其中 θ = arccos a。

**Theorem 1.3 (When the phase amplitude reaches one).**

$$-1 < a < 1 \implies (\gamma = 1 \iff \operatorname{cos}(\frac{\alpha}{2}) = 0 \land \operatorname{cos}(\frac{\beta}{2}) = 0 \land (u \cdot v)^{2} < 1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder.phase_amplitude_eq_one_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the noncentral scalar hypothesis −1 < a < 1, the phase amplitude is γ = t/(1 − a²). Saturation forces the sum of the imaginary parts of P and Q to vanish. That sum is twice (cᵦsₐu + cₐsᵦv). At saturation t is positive, so both sine factors are nonzero and the squared axis dot product is strictly less than one. The latter gives independent axes, so both cosine factors vanish. Conversely two half-turns on nonparallel axes make the same sum vanish and force saturation.

在 −1 < a < 1 时，γ = t/(1 − a²)。若 γ = 1，两虚部之和为零，且 t > 0。两个正弦因子均非零，转轴线性无关，故两个半角余弦均为零。反过来，绕不平行轴的两次半转使虚部和为零，从而 γ = 1。

Write θ = arccos a, γ = t/(1 − a²), τₙ = γ sin²(nθ), Fₙ = 16τₙ(1 − τₙ), and m = min(γ, 1/2). Fₙ is the maximum squared chord over all pure unit probes, and A(n) means that all these probes agree. The horizons include zero. The rational results assume −1 < a < 1. For irrational θ/π this bound follows because a = −1 and a = 1 give phase ratios 1 and 0, respectively.

记 θ = arccos a、γ = t/(1 − a²)、τₙ = γ sin²(nθ)、Fₙ = 16τₙ(1 − τₙ)、m = min(γ, 1/2)。Fₙ 是单位纯探针上的最大弦长平方，A(n) 表示所有这些探针在第 n 轮后重合。轮数从零开始。有理相位的结论假设 −1 < a < 1。若 θ/π 无理，此界自动成立，因为 a = −1 与 a = 1 分别给出相位比值 1 与 0。

**Theorem 1.4 (Rational agreement horizons · 有理相位的重合轮数).**

$$\begin{aligned}(\forall n, (\operatorname{A}(n) \iff L \mid n))\\\land L = \min\{n \mid 0<n \land \operatorname{A}(n)\}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder.rational_agreement_horizons` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write θ/π = p/q in lowest terms with q > 0. The least positive agreement horizon L is 1 if γ = 0, q if 0 < γ < 1, and q/gcd(q, 2) if γ = 1. For positive amplitude the roots τₙ = 0 and τₙ = 1 reduce agreement to vanishing of n times the circle step 2θ at γ < 1, or of n times 4θ at γ = 1, on the circle of circumference 2π. These steps have orders q and q/gcd(q, 2). Thus all agreement horizons are multiples of L.

设 θ/π = p/q 为最简分数，q > 0。首次正轮数重合出现在第 L 轮。γ = 0 时 L = 1，0 < γ < 1 时 L = q，γ = 1 时 L = q/gcd(q, 2)。当 γ > 0，τₙ = 0 或 1 的条件等价于在周长为 2π 的圆上，2θ 的 n 倍在 γ < 1 时为零，或 4θ 的 n 倍在 γ = 1 时为零。两步长的阶分别为 q 与 q/gcd(q, 2)，所以全部重合轮数恰为 L 的倍数。

**Theorem 1.5 (Exact rational range · 有理相位的精确值域).**

$$\{F_{n} \mid n \in \mathbb{N}\} = \{16T_{j}(1-T_{j}) \mid 0 \leq j < q\}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder.rational_maximal_chord_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the same reduced p/q, the right-hand set uses Tⱼ = γ sin²(jπ/q). Coprimality makes multiplication by p permute the residues modulo q. The orbit visits every grid phase, so evaluating the sharp chord law on the grid gives the exact range.

沿用最简分数 p/q，右边集合中的 Tⱼ = γ sin²(jπ/q)。由于 p 与 q 互素，乘以 p 置换模 q 的剩余类。轨道经过网格的每个相位，将网格相位代入尖锐弦长公式即可得到精确值域。

**Theorem 1.6 (Irrational agreement · 无理相位的重合).**

$$\operatorname{Irrational}(\frac{\theta}{\pi}) \implies (\operatorname{A}(n) \iff \gamma = 0 \lor n = 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder.irrational_agreement_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If θ/π is irrational, 2θ has infinite order on the circle of circumference 2π. So does 4θ. At positive amplitude agreement requires the corresponding multiple to vanish, which forces n = 0.

若 θ/π 无理，则 2θ 与 4θ 在周长为 2π 的圆上均有无限阶。当 γ > 0 时，重合意味着相应步长的 n 倍为零，因此 n = 0。

**Theorem 1.7 (Closure of the irrational range · 无理相位值域的闭包).**

$$\operatorname{Irrational}(\frac{\theta}{\pi}) \implies \overline{\{F_{n} \mid n \in \mathbb{N}\}} = [0, 16m(1-m)]$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder.irrational_maximal_chord_closure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For irrational θ/π the integer orbit of 2θ is dense on the phase circle. The chord function is even, so integer and natural horizons have the same chord range. The continuous phase weight (1 − cos z)/2 spans [0, 1]. Hence τ spans [0, γ], and the parabola 16τ(1 − τ) has range [0, 16m(1 − m)] there. Continuity and density give the closure.

若 θ/π 无理，步长 2θ 的整数轨道在相位圆上稠密。弦长函数为偶函数，所以整数轮数与自然数轮数给出同一值域。连续相位权重 (1 − cos z)/2 取遍 [0, 1]，故 τ 取遍 [0, γ]。抛物线 16τ(1 − τ) 在此区间的值域为 [0, 16m(1 − m)]，由连续性和稠密性得到闭包。

**Theorem 1.8 (Attainment of the upper endpoint · 上端点的达到条件).**

$$\operatorname{Irrational}(\frac{\theta}{\pi}) \implies (\begin{aligned}(\forall n \in \mathbb{N}, (F_{n} = 16m(1-m) \iff \gamma = 0 \lor (\frac{1}{2} < \gamma < 1 \land \sin^{2}(n\theta) = \frac{1}{2\gamma})))\\\land (0 < \gamma \implies \Vert\{n \in \mathbb{N} \mid F_{n} = 16m(1-m)\}\Vert \leq 1)\end{aligned})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder.irrational_maximal_chord_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume θ/π is irrational. Equality at the upper endpoint is equivalent to τₙ = m. For γ = 0 this holds at every horizon. For 0 < γ ≤ 1/2 it requires nθ to be an odd multiple of π/2. For γ = 1 it requires nθ to be an odd multiple of π/4. Both contradict irrationality. In the remaining range 1/2 < γ < 1 the chord formula gives equality precisely when sin²(nθ) = 1/(2γ). At positive amplitude, two attaining horizons have equal squared sines. This forces either their difference or their sum times θ to be a multiple of π. Irrationality then forces the horizons to be equal.

假设 θ/π 无理。达到上端点等价于 τₙ = m。γ = 0 时每一轮都达到上端点。0 < γ ≤ 1/2 时，nθ 必须是 π/2 的奇数倍。γ = 1 时，nθ 必须是 π/4 的奇数倍。两者均与无理性矛盾。当 1/2 < γ < 1 时，弦长公式给出取等的充要条件 sin²(nθ) = 1/(2γ)。振幅为正时，若两个轮数均达到上端点，则对应的正弦平方相等，它们的差或和乘 θ 必为 π 的整数倍，由无理性可知两个轮数相同。

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder.irrational_agreement_iff`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder.irrational_maximal_chord_attainment`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder.irrational_maximal_chord_closure`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder.phase_amplitude_eq_one_iff`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder.rational_agreement_horizons`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder.rational_maximal_chord_range`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder.repeated_order_geometry`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseOrder.repeated_order_phase`
- Dependency: [D5/S3/Quantum/AURICOmega/UnitQuaternionPolar](../../AURICOmega/UnitQuaternionPolar.md)
- Dependency: [D5/S3/Quantum/Dynamics/TwoPulseOrder](../TwoPulseOrder.md)
