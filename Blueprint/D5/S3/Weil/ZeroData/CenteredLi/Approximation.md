# Centered canonical Li differences and their exact square mean

## Abstract

The centered first differences of the canonical Li coefficients are approximated in discrete square mean by the actual inclusive zero packets, and their exact tail and total square means equal the squared-multiplicity spectral energies.

Let lambda(n) be the derivative-defined canonical Li coefficient and let H(n) be the nth harmonic number, with both zeroth values equal to zero. The centering h(n) and centered first difference c(n) are defined below. Every sum over range(N) uses exactly the natural indices from zero through N minus one; at N equal to zero this sum is empty and its normalized square mean is defined to be zero.

$\begin{aligned}\forall n \in \mathbb{N},\; \operatorname{h}\left(n\right) = \frac{\operatorname{H}\left(n\right) - \operatorname{log}\left(2 \cdot \pi\right)}{2}\\\forall n \in \mathbb{N},\; \operatorname{c}\left(n\right) = \operatorname{lambda}\left(n + 1\right) - \operatorname{lambda}\left(n\right) - \operatorname{h}\left(n\right)\end{aligned}$

For an input hRH to the standard RiemannHypothesis proposition, I(hRH) is the set of distinct actual nontrivial zeta zeros with positive imaginary part. Write gamma(hRH,j) for the positive ordinate and m(hRH,j) for its analytic multiplicity. RH places the zero at one half plus i times its ordinate and makes its Cayley ratio have unit norm. The classical zeta application supplies this input from D5.S3.Zeros.GRH.riemannHypothesis. Analytic multiplicities are retained throughout; no simplicity or minimum spacing hypothesis is imposed.

$\begin{aligned}\forall t \in \mathbb{R},\; \operatorname{a}\left(t\right) = \frac{1}{\frac{1}{2} + \mathrm{i} \cdot t}\\\forall t \in \mathbb{R},\; \operatorname{q}\left(t\right) = 1 - \operatorname{a}\left(t\right)\end{aligned}$

The finite real packet includes every positive ordinate at or below T. Its factor two includes the conjugate zero with negative ordinate. Thus a zero exactly at T belongs to the packet and is omitted from the strict tail. The definitions also apply to nonpositive real T, when the packet is empty.

$\forall hRH \in RiemannHypothesis,\; \forall T \in \mathbb{R},\; \forall n \in \mathbb{N},\; \operatorname{p}\left(hRH, T, n\right) = \sum_{j \in \operatorname{I}\left(hRH\right), \operatorname{gamma}\left(hRH, j\right) \le T} 2 \cdot \operatorname{m}\left(hRH, j\right) \cdot \Re (\operatorname{a}\left(\operatorname{gamma}\left(hRH, j\right)\right) \cdot \operatorname{q}\left(\operatorname{gamma}\left(hRH, j\right)\right)^{n})$

**Theorem 1.1 (Approximation by every sufficiently high actual zero packet).**

$$\forall hRH \in RiemannHypothesis,\; \forall epsilon \in \mathbb{R},\; 0 < epsilon \Rightarrow \left(\exists V0 \in \mathbb{R},\; \forall T \in \mathbb{R},\; V0 \le T \Rightarrow \left(\exists N0 \in \mathbb{N},\; \forall N \in \mathbb{N},\; N0 \le N \Rightarrow \sqrt{\frac{\sum_{k \in \operatorname{range}\left(N\right)} \left(\operatorname{c}\left(k\right) - \operatorname{p}\left(hRH, T, k\right)\right)^{2}}{N}} < epsilon\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Approximation.actual_centered_packet_approximation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each positive epsilon there is a real packet threshold V0. For every fixed T at or above that threshold, the displayed root mean square is eventually below epsilon as N increases. The natural threshold N0 may depend on epsilon and T.

Use the auxiliary height U equal to the square root of N. Group the entire finite packet between T and U into unit ordinate bins, and separate the even and odd bin labels. Selecting one zero from every occupied bin of a single parity gives ordinate separation at least one. The angle derivative gives a common angular separation of at least one divided by five U squared. The separated exponential Gram estimate and integer sampling bound therefore apply uniformly when U squared is at most N.

Finite product convex averaging restores all original complex coefficients in each bin. The local counting bound controls the squared bin amplitude by a constant times log(k+3) squared divided by k squared for integer k at least sixteen. This majorant is summable, so its omitted tail tends to zero. The construction uses no separation between zeros inside one bin.

The exact decomposition of c into the packet, smooth head, counting discrepancy and harmonic drift has the signs displayed below. Two square-integrable Fourier densities represent the discrepancy remainder, with the second Fourier coefficient multiplied by n. Parseval controls the finite square mean of both terms. At U equal to the square root of N, this remainder and the smooth head have vanishing root mean square. The exact harmonic drift has the same property.

Here J is the integral from zero to U of the paired Cayley kernel times the derivative of the Riemann-von Mangoldt main term. Write E for the inclusive positive zero count minus that main term. The remainder R is minus E(U) times the kernel at U, minus the integral above U of E times the derivative of the kernel. The boundary therefore uses the same inclusive count as the finite packet.

$\begin{aligned}\forall hRH \in RiemannHypothesis,\; \exists H0 \in \mathbb{R},\; 0 < H0 \land \left(\forall U \in \mathbb{R},\; H0 \le U \Rightarrow \left(\forall n \in \mathbb{N},\; \operatorname{c}\left(n\right) = \operatorname{p}\left(hRH, U, n\right) - \operatorname{J}\left(U, n\right) + \operatorname{R}\left(hRH, U, n\right) + \operatorname{r}\left(n\right)\right)\right)\\\forall n \in \mathbb{N},\; \operatorname{r}\left(n\right) = \frac{\operatorname{H}\left(n\right) - \operatorname{H}\left(\left\lfloor\frac{n}{2}\right\rfloor\right) - \operatorname{log}\left(2\right)}{2}\end{aligned}$

**Theorem 1.2 (The exact strict-tail square mean).**

$$\forall hRH \in RiemannHypothesis,\; \forall T \in \mathbb{R},\; \lim_{N \in \mathbb{N}, N \to \infty} \frac{\sum_{k \in \operatorname{range}\left(N\right)} \left(\operatorname{c}\left(k\right) - \operatorname{p}\left(hRH, T, k\right)\right)^{2}}{N} = \sum_{j \in \operatorname{I}\left(hRH\right), T < \operatorname{gamma}\left(hRH, j\right)} \frac{2 \cdot \operatorname{m}\left(hRH, j\right)^{2}}{\operatorname{gamma}\left(hRH, j\right)^{2} + \frac{1}{4}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Approximation.actual_centered_li_tail_meanSquare` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This identity holds for every real T. The sum is over distinct positive-ordinate zeros strictly above T. Each summand contains the square of its analytic multiplicity and the factor two for the two ordinate signs. The series is summable.

Fix a comparison cutoff V at or above T. First let N tend to infinity in the finite packet between T and V. Geometric Cesaro orthogonality removes every cross term between distinct Cayley frequencies, including the two conjugate frequencies of a pair. The finite square mean tends to the corresponding diagonal energy. The reverse triangle inequality bounds the difference between this packet norm and the norm of c minus the packet at T by the approximation error at V. Then let V tend to infinity. The approximation error vanishes and the finite diagonal energies tend to the strict-tail sum. This order of limits requires no interchange of an infinite zero sum with a Cesaro average.

At T equal to zero the positive-ordinate packet is empty and the strict tail contains every positive-ordinate zero. The tail identity therefore gives the complete square mean below. The energy retains the squares of the analytic multiplicities.

$\forall hRH \in RiemannHypothesis,\; \lim_{N \in \mathbb{N}, N \to \infty} \frac{\sum_{k \in \operatorname{range}\left(N\right)} \operatorname{c}\left(k\right)^{2}}{N} = \sum_{j \in \operatorname{I}\left(hRH\right)} \frac{2 \cdot \operatorname{m}\left(hRH, j\right)^{2}}{\operatorname{gamma}\left(hRH, j\right)^{2} + \frac{1}{4}}$

The Fourier-coefficient treatment of counting discrepancy and the use of Parseval follow the mechanism in Juan Arias de Reyna, Asymptotics of Keiper-Li coefficients, Functiones et Approximatio 45(1), 7-21, DOI 10.7169/facm/1317045228. The coefficients here use Li's derivative normalization; the Keiper normalization in that paper must be distinguished from it.

## References

- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Approximation.actual_centered_li_tail_meanSquare`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Approximation.actual_centered_packet_approximation`
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/ActualDecomposition](ActualDecomposition.md)
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Centering](Centering.md)
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Energy](Energy.md)
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Packet](Packet.md)
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Remainder](Remainder.md)
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Smooth](Smooth.md)
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy](SpectrumEnergy.md)
- Dependency: [D5/S3/Weil/ZeroData/ZetaSpectrumLocalCount](../ZetaSpectrumLocalCount.md)
