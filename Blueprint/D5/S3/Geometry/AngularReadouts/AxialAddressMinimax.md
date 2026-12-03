# Angular error under address calibration drift

## Abstract

How much can two axial rotations conceal their difference by changing the distribution of the bilateral gate address?

For each finite real slope t write Qₜ=(1,t,0,0), with squared norm 1+t², and let qₜ=Qₜ/√(1+t²) be its unit rotor. The second route uses slope s in the same construction. Each of the 64 labeled addresses picks raw trigrams L,R=(1,±1,±1,±1). Form Tₜ=L Qₜ conjugate(R), using the unnormalized rotor numerator Qₜ. For a nonzero reference h let z be the Euclidean inner product of Tₜ with h. The squared normalized overlap is X=z²/(‖Tₜ‖²‖h‖²) and the click probability is 8(1+3X−4X²)/15. Each route has a probability law on the addresses. The same reference h is used for the two routes.

Identify (a,b,c,d) with the Mathlib quaternion a+bi+cj+dk. Four.ham calls Mathlib quaternion multiplication in these coordinates and Four.conj calls star. For a three-bit address with true for a positive imaginary sign, the gate definition calls HurwitzEndpointMoment.unit at those bits and doubles the resulting quaternion. At a fixed address let Lᵤ=L/2 and Rᵤ=R/2. The raw vector Tₜ equals 4√(1+t²) times the transported unit signal Lᵤ qₜ conjugate(Rᵤ). Hence ‖Tₜ‖²=16(1+t²). For B=(1+t²)‖h‖² and z equal to the dot product of L Qₜ conjugate(R) with h, the overlap is X=z²/(16B) and the click function calls PairedRouteReference.meter with arguments B and z. These coordinates let the 64 gate polynomials be evaluated in the proof.

**Theorem 1.1 (The complete attainable angular tolerances).**

$$\begin{aligned}&v(t)=\frac{t^2}{(1+t^2)^2},\\&\tau=\frac{4}{3}\lvert v(t)-v(s)\rvert,\\&A(d,e) \Leftrightarrow 0\le d \land \max(\tau-d,0)\le5e\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/AxialAddressMinimax.axial_address_minimax` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A(d,e) means that two nonnegative, unit-mass address distributions exist with total variation at most d and with absolute click-rate difference at most e at every nonzero h. Total variation is half the sum of absolute differences of the 64 weights. Thus the least attainable uniform error for d≥0 is max(τ−d,0)/5. Optimizing over all shared address distributions, the least uniform error is τ/5. Giving all weight to one address can yield a larger error. At d≥τ the two angular functions can coincide. Slopes with the same v already have zero minimum at d=0.

Subtract the mean response on the four coordinate axes from the mean on the four directions (1,±1,0,0),(0,0,1,±1). For either route the contrast equals 2a/5−2/15−8v/15, where a is the mass of addresses whose six signs multiply to +1. The Hamilton product and the click law give this identity for each of the 64 addresses. Changing the address distribution changes its positive-parity mass by at most the total variation. A uniform error e changes the difference of the two means by at most 2e.

For attainment assign equal weights within each parity class. A fully uniform address table on both routes bounds the angular difference by τ/5. In the polynomial proof, group the squared reference coordinates into the pairs (0,1) and (2,3). The residual quartic has absolute value at most twice the squared sum of these four squared coordinates. At the matching endpoint choose positive-parity masses (2−4v(s))/3 and (2−4v(t))/3 respectively. The two physical readouts then agree at every h, and the total variation is τ. For 0≤d<τ mix these matching tables into the common uniform tables in the proportion d/τ.

The one-turn and two-turn rational waist rotors have slopes 144/745 and 65/756. With no drift, the least uniform click-rate difference is 2425135680/331500729121. The corresponding exact-matching drift is five times this number. The model allows arbitrary address probabilities. A height-constrained preparation must additionally realize the selected table. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7341775797

Now use each route's same address distribution at the identity and its own terminal slope. Put B for the statement that any pair of probability tables whose two exposure errors are uniformly at most e satisfies 2τ/15≤e. For 0≤λ≤1, let I(λ) mean that there exist two probability tables with total variation λτ, starting error uniformly at most 2λτ/5, and terminal error uniformly at most (1−λ)τ/5.

**Theorem 1.2 (Contrasts and interpolation for two exposures).**

$$B \land \forall \lambda, (0\le\lambda\le1 \Rightarrow I(\lambda))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/AxialAddressMinimax.two_exposure_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the identity the four-axis mean is 4/5 minus two fifths of the positive-parity mass. Combining its discrepancy with the terminal contrast yields the stated floor. Mixing the endpoint-matching tables into the uniform pair with weight λ yields the exact drift. At the start the quartic angular factor has absolute value at most one. At the endpoint the unmatched uniform fraction determines the error bound.

## References

- Truth anchor: `D5/S3/Geometry/AngularReadouts/AxialAddressMinimax.axial_address_minimax`
- Truth anchor: `D5/S3/Geometry/AngularReadouts/AxialAddressMinimax.two_exposure_bounds`
- Dependency: [D5/S3/Geometry/AngularReadouts/PairedRouteReference](PairedRouteReference.md)
- Dependency: [D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment](../UnitQuaternions/HurwitzEndpointMoment.md)
