# Amplitude Damping under Individual Excitation Caps

## Abstract

Exact amplitude-damping distances under separate excitation caps on two qubit preparations.

**Theorem 1.1 (Joint attainment by a midpoint floor depending on the axial tilt).**

$$(0 \leq a \leq 1 \land 0 \leq c_1 \land 0 \leq c_2) \Rightarrow (((\exists r,s, \Delta(r,s)=d \land P(r,s) \land t(r,s)=t \land \Delta(F_a(r),F_a(s))=D) \iff 0 \leq d \leq 1 \land 0 \leq t \leq d \land C \leq 1-t \land (t \leq q \Rightarrow qC^2\leq(1-q)(q-t^2)) \land D=Q(a,d,t)))$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumChannels/ContractionGeometry/AmplitudeDampingIndividualCaps.amplitude_damping_individual_joint_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the amplitude-damping model of Quantum Geometry Section 4.2.2, an excitation population at most half of one minus the preparation floor is equivalent to a Bloch height at least that floor. P denotes the two individual population inequalities, and r and s range over qubit density states. Delta denotes trace distance. The map F sub a is amplitude damping with retention a between zero and one, and Q is its chord-output function. The trace-one relation makes the absolute population difference equal to the axial half-chord t. Assign the higher state to the stricter floor h and the lower state to the other floor b. The midpoint floor C is the larger of h minus t and b plus t, and q is d squared. Realizing this midpoint floor via the pair-average chord theorem supplies a pair, which can be swapped to recover the given labels.

The midpoint cannot exceed one minus t. Up to tilt d squared the perpendicular slice of the lens gives an additional squared inequality. At tilt d squared and positive input distance the two bounds coincide. At zero input distance the tilt is zero, the squared inequality reads zero at most zero, and the remaining cap is C at most one. The squared form also applies at unit input distance without division.

**Theorem 1.2 (Feasibility and the full closed-form tilt and distance graph).**

$$(0 \leq a \leq 1 \land 0 \leq c_1 \leq 1 \land 0 \leq c_2 \leq 1) \Rightarrow (((\exists r,s, \Delta(r,s)=d \land P(r,s) \land t(r,s)=t \land \Delta(F_a(r),F_a(s))=D) \iff Feasible(d) \land L \leq t \leq U \land D=Q(a,d,t)))$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumChannels/ContractionGeometry/AmplitudeDampingIndividualCaps.amplitude_damping_individual_chord_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both preparation floors are between zero and one. Write q for d squared and R(x) for the transverse slice radius at height x, the square root of one minus x squared. The distance is feasible exactly when it is nonnegative and twice q is at most one minus the product of the floors plus the product of their slice radii. Set B equal to d times R(d). The lower tilt is the maximum of zero and q times h minus B times R(h). When b plus twice q is at most one, the upper tilt is the smaller of d and half of one minus b. Otherwise it is B times R(b) minus q times b. Completing the square gives the radical endpoints on the low-tilt branch. Comparing the endpoints gives the radical feasibility inequality.

The distance criterion also has a direct geometric proof. At fixed heights, opposite transverse radii maximize the separation. The two polar angles lie between zero and a right angle, so the separation increases with their sum and is largest at the two floor heights. Moving both extremizing states toward the north pole by the same fraction stays within their caps and realizes every shorter distance.

At zero input distance the two tilts coincide at zero. At unit input distance both floors must vanish and only zero tilt occurs. With equal floors the lower tilt is zero whenever feasible. If either floor is one, its state is the north pole and the lower tilt equals q. The other state can be mixed. For floors one and zero at input distance one half, the north pole paired with the origin gives tilt one half. Paired with the unit vector with coordinates minus square root of three over two, zero, and one half, it gives tilt one quarter.

**Theorem 1.3 (Sharp output interval and exact equality cases).**

$$(0 \leq a \leq 1 \land 0 \leq c_1 \leq 1 \land 0 \leq c_2 \leq 1) \Rightarrow (((\exists r,s, \Delta(r,s)=d \land P(r,s) \land \Delta(F_a(r),F_a(s))=D) \iff Feasible(d) \land Q(a,d,U) \leq D \leq Q(a,d,L)) \land (\forall r,s, (\Delta(r,s)=d \land P(r,s) \Rightarrow (0 < a < 1 \Rightarrow (\Delta(F_a(r),F_a(s))=Q(a,d,U) \iff t(r,s)=U) \land (\Delta(F_a(r),F_a(s))=Q(a,d,L) \iff t(r,s)=L)) \land (a=0 \Rightarrow \Delta(F_a(r),F_a(s))=0) \land (a=1 \Rightarrow \Delta(F_a(r),F_a(s))=d))))$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumChannels/ContractionGeometry/AmplitudeDampingIndividualCaps.amplitude_damping_individual_distance_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stefan Huber, Robert König, and Marco Tomamichel (2020). *Jointly Constrained Semidefinite Bilinear Programming With an Application to Dobrushin Curves*. DOI: [10.1109/TIT.2019.2939474](https://doi.org/10.1109/TIT.2019.2939474). URL: <https://arxiv.org/abs/1808.03182>.

*Acknowledgement.* Leonardo Oleynik, Junaid Ur Rehman, Hayder Al-Hraishawi, and Symeon Chatzinotas (2024). *Variational Estimation of Optimal Signal States for Quantum Channels*. DOI: [10.1109/TQE.2024.3393416](https://doi.org/10.1109/TQE.2024.3393416). URL: <https://orbilu.uni.lu/handle/10993/62343>.

*Commentary.*

The affine damping law is continuous and decreases with the absolute axial tilt. Partial damping makes the decrease strict, so the largest tilt gives exactly the smallest distance and the smallest tilt gives exactly the largest distance. Full damping gives zero distance and unit retention gives the input distance. At half retention the north-pole example has output interval from one quarter to the square root of seven over eight.

Huber, König, and Tomamichel optimize under an input-distance upper bound and individual energy caps. Oleynik et al. identify the unconstrained equatorial optimum. The fixed-distance graph here also classifies the least distinguishable pairs and all intermediate values.

## References

- Truth anchor: `D5/S3/QuantumChannels/ContractionGeometry/AmplitudeDampingIndividualCaps.amplitude_damping_individual_chord_iff`
- Truth anchor: `D5/S3/QuantumChannels/ContractionGeometry/AmplitudeDampingIndividualCaps.amplitude_damping_individual_distance_interval`
- Truth anchor: `D5/S3/QuantumChannels/ContractionGeometry/AmplitudeDampingIndividualCaps.amplitude_damping_individual_joint_iff`
- Dependency: [D5/S3/QuantumChannels/ContractionGeometry/AmplitudeDampingDistanceInterval](AmplitudeDampingDistanceInterval.md)
