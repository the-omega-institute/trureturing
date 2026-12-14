# Maximizing Four-Observable Planes

## Abstract

Equality at the positive upper endpoint of the fixed-state four-observable ratio.

Let I be the finite linearly ordered matrix index set and F the four indices in the frame domain. Density(I) consists of positive semidefinite trace-one matrices and Mat(I,C) consists of complex square matrices on I. G and W are the entrywise real and imaginary parts of the trace pairing Tr(ρ(A−Tr(ρA)Id)(B−Tr(ρB)Id)) of two family members A and B. G > 0 means positive definiteness. Unitary denotes the unitary group of the indicated matrix algebra.

For weights p, Space(p) is the real orthogonal covariance coordinate space. Frame denotes linear isometries from the real Euclidean space on F. Live(p) consists of pairs i < j of positive total weight. P is the real coordinate plane of a live pair and s is its speed |p(j)−p(i)|/(p(i)+p(j)). The first and second largest speeds c1 and c2 count live pairs with multiplicity and pad with zero. On a live pair, T sends (u,v) to (wv,−wu), where w = (p(j)−p(i))/(p(i)+p(j)). It vanishes on the diagonal coordinates. The map x takes Hermitian matrices in the diagonal basis to their orthogonal weighted, centered coordinates at diag(p). The sum of subspaces denotes their real linear span.

**Theorem 1.1 (The maximizing compression planes).**

$$\begin{aligned}\forall p\in \mathbb{R}^{I}, (\forall i\in I, 0\le \operatorname{p}\left(i\right))\land \sum_{i\in I} \operatorname{p}\left(i\right)=1\implies\\0<c_{2}\implies \forall Q\in \operatorname{Frame}\left(\operatorname{Space}\left(p\right)\right), V:=\operatorname{range}\left(Q\right),\\(\operatorname{det}\left(Q^{*}T_{p}Q\right)=c_{1}^{2}c_{2}^{2}\\\Leftrightarrow T_{p}(V)\subseteq V\land\\(\forall e\in \operatorname{Live}\left(p\right), c_{2}<\operatorname{s}\left(e\right)\implies P_{e}\subseteq V)\land\\V\subseteq \sum_{e\in \operatorname{Live}\left(p\right),c_{2}\le \operatorname{s}\left(e\right)} P_{e})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateFourObservableEquality.compression_spectral_maximum_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let Q be an orthonormal four-frame in the orthogonal covariance coordinates of a normalized list of nonnegative weights. Let c1 and c2 be the two leading absolute live-pair speeds, with c2 positive. The compression determinant equals the square of c1 times c2 exactly when the range V of Q is invariant under the skew map, contains every pair plane of speed strictly above c2, and lies in the sum of pair planes of speed at least c2. The square of the skew map acts on each pair plane by minus its squared speed. When c1 exceeds c2 there is one faster pair plane. The first block of a maximizing frame spans that plane, and the second lies at speed c2. When the speeds coincide there is no required faster pair. Both invariant blocks lie in the common speed space, which can admit mixtures of pair planes.

**Theorem 1.2 (Equality for Hermitian observables at a fixed state).**

$$\begin{aligned}\forall \rho\in \operatorname{Density}\left(I\right),\\\exists p\in \mathbb{R}^{I}, (\forall i\in I, 0\le \operatorname{p}\left(i\right))\land \sum_{i\in I} \operatorname{p}\left(i\right)=1\land\\\exists U\in \operatorname{Unitary}\left(\operatorname{Mat}\left(I, \mathbb{C}\right)\right), \operatorname{diag}\left(p\right)=U^{*}\rho U\land\\(0<c_{2}\implies \forall A:F\to \operatorname{Mat}\left(I, \mathbb{C}\right), (\forall k\in F, \operatorname{Hermitian}\left(\operatorname{A}\left(k\right)\right))\land \operatorname{G}\left(\rho, A\right)>0\implies\\V:=\operatorname{span}\left(\{\operatorname{x}\left(U^{*}\operatorname{A}\left(k\right) U\right)\mid k\in F\}\right),\\(\frac{\operatorname{det}\left(\operatorname{W}\left(\rho, A\right)\right)}{\operatorname{det}\left(\operatorname{G}\left(\rho, A\right)\right)}=c_{1}^{2}c_{2}^{2}\\\Leftrightarrow T_{p}(V)\subseteq V\land\\(\forall e\in \operatorname{Live}\left(p\right), c_{2}<\operatorname{s}\left(e\right)\implies P_{e}\subseteq V)\land\\V\subseteq \sum_{e\in \operatorname{Live}\left(p\right),c_{2}\le \operatorname{s}\left(e\right)} P_{e}))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateFourObservableEquality.fixed_state_maximum_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each density state, choose a unitary eigenbasis for all Hermitian quadruples. Conjugate the observables into that basis and take the span of their weighted centered covariance coordinates. For every quadruple with positive-definite covariance and positive second speed, its alternating determinant divided by its covariance determinant reaches the positive bound exactly when this span satisfies the three compression-plane conditions. Unitary conjugation preserves the two Gram matrices, and whitening preserves the span and cancels the common determinant factor.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateFourObservableEquality.compression_spectral_maximum_iff`
- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateFourObservableEquality.fixed_state_maximum_iff`
- Dependency: [D5/S3/QuantumBounds/Designs/FixedStateFourObservable](FixedStateFourObservable.md)
