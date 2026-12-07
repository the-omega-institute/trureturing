# Amplitude Damping at Fixed Distance and Pair-Average Excitation

## Abstract

Exact output trace distances for physical amplitude damping at fixed input trace distance and bounded pair-average excitation.

**Theorem 1.1 (Trace distance of the affine Bloch images).**

$$0 \leq a \leq 1 \Rightarrow \forall r,s, \Delta(F_a(r),F_a(s))=Q(a,\Delta(r,s),t(r,s))$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumChannels/ContractionGeometry/AmplitudeDampingDistanceInterval.traceDistance_dampedState` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The pair variables range over qubit density states. Delta denotes finite trace distance, t denotes the absolute axial half-chord, and Q is the square root of a times d squared minus a times one minus a times t squared.

The book's affine map retains the two transverse coordinates by the square root of the retention parameter and its axial coordinate by the retention parameter. The affine shift cancels in the half-difference. The north-pole ball criterion supplies physical output states. The traceless Bloch trace-norm identity computes their finite trace distance.

**Theorem 1.2 (Joint feasibility and attainment of the axial half-chord and output distance).**

$$0 \leq a \leq 1 \Rightarrow 0 \leq c \Rightarrow ((\exists r,s, (\Delta(r,s)=d \land E(r,s) \leq E_{\mathrm{cap}} \land t(r,s)=t \land \Delta(F_a(r),F_a(s))=D)) \iff 0 \leq d \land d^2+c^2 \leq 1 \land 0 \leq t \leq T(d,c) \land D=Q(a,d,t))$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumChannels/ContractionGeometry/AmplitudeDampingDistanceInterval.amplitude_damping_chord_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual pair-average excited-state population is $E(r,s)=\frac{1-m_z}{2}$, where $m_z$ is the height of the Bloch midpoint. The given budget $E_{\mathrm{cap}}$ sets $c=1-2E_{\mathrm{cap}}$. The preparation condition $(E(r,s) \leq E_{\mathrm{cap}} \iff c \leq m_z)$ applies to the pair. Averaging the two squared endpoint radii gives the preparation region. Every axial magnitude from zero to the piecewise limit is realized. The limit is d for c at most one minus d, one minus c for the remaining c at most one minus d squared, and d times the square root of one minus the ratio of c squared to one minus d squared above that.

For low tilt the perpendicular midpoint on the intersection of the two endpoint spheres attains the maximal midpoint height. A nonnegative weighted combination of the endpoint ball inequalities and the squared distance from this midpoint certifies that bound. For high tilt the upper endpoint lies at the north pole. Coincident and antipodal input states are included.

**Theorem 1.3 (Sharp pair-average lower boundary and full interval attainment).**

$$0 \leq a \leq 1 \Rightarrow 0 \leq c \Rightarrow ((\exists r,s, (\Delta(r,s)=d \land E(r,s) \leq E_{\mathrm{cap}} \land \Delta(F_a(r),F_a(s))=D)) \iff 0 \leq d \land d^2+c^2 \leq 1 \land Q(a,d,T(d,c)) \leq D \leq \sqrt{a}d) \land (0 < a < 1 \Rightarrow \forall r,s, \Delta(r,s)=d \land E(r,s) \leq E_{\mathrm{cap}} \Rightarrow (\Delta(F_a(r),F_a(s))=Q(a,d,T(d,c)) \iff t(r,s)=T(d,c)) \land (\Delta(F_a(r),F_a(s))=\sqrt{a}d \iff t(r,s)=0))$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumChannels/ContractionGeometry/AmplitudeDampingDistanceInterval.amplitude_damping_distance_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stefan Huber, Robert König, and Marco Tomamichel (2020). *Jointly Constrained Semidefinite Bilinear Programming With an Application to Dobrushin Curves*. DOI: [10.1109/TIT.2019.2939474](https://doi.org/10.1109/TIT.2019.2939474). URL: <https://arxiv.org/abs/1808.03182>.

*Acknowledgement.* Leonardo Oleynik, Junaid Ur Rehman, Hayder Al-Hraishawi, and Symeon Chatzinotas (2024). *Variational Estimation of Optimal Signal States for Quantum Channels*. DOI: [10.1109/TQE.2024.3393416](https://doi.org/10.1109/TQE.2024.3393416). URL: <https://orbilu.uni.lu/handle/10993/62343>.

*Commentary.*

The sharp lower boundary uses the maximal axial half-chord. The upper boundary uses a horizontal half-chord. With partial damping these are the exact equality conditions, and inversion of the squared distance gives a physical pair for every intermediate distance. At zero retention the output distance is zero, and at unit retention it is the input distance.

Huber, König, and Tomamichel, Sections 4.2 and 4.3, impose individual energy caps and maximize output distinguishability under an input-distance upper bound. Oleynik et al., Sections IV-A and V-A, identify the unconstrained equatorial optimum. The pair-average lower boundary and full attainment here concern a fixed input distance.

## References

- Truth anchor: `D5/S3/QuantumChannels/ContractionGeometry/AmplitudeDampingDistanceInterval.amplitude_damping_chord_iff`
- Truth anchor: `D5/S3/QuantumChannels/ContractionGeometry/AmplitudeDampingDistanceInterval.amplitude_damping_distance_interval`
- Truth anchor: `D5/S3/QuantumChannels/ContractionGeometry/AmplitudeDampingDistanceInterval.traceDistance_dampedState`
- Dependency: [D5/S3/Quantum/Information/ActualQubitChordObstruction](../../Quantum/Information/ActualQubitChordObstruction.md)
- Dependency: [D5/S3/Quantum/Recovery/FlagPooling/PetzQubitFlagPoolingBasic](../../Quantum/Recovery/FlagPooling/PetzQubitFlagPoolingBasic.md)
- Dependency: [D5/S3/QuantumChannels/ContractionGeometry/NorthPoleBallCriterion](NorthPoleBallCriterion.md)
