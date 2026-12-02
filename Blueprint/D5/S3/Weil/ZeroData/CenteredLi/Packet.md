# Clustered Li packets without a spacing assumption

## Abstract

Local zero counts and clustered exponential estimates control complete moving Li packets.

All packets retain the original complex coefficient phases and the spectrum multiplicities. Unit bins separate by parity only between bins; no separation is required inside a bin. The constants below depend on the spectrum and its local counting bound, and never on the finite packet or sample-size parameters.

**Theorem 1.1 (Mem cut).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.mem_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.mem_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive-ordinate spectrum S, real T and index j, membership in the inclusive cutoff at T is equivalent to gamma(j)<=T.

**Theorem 1.2 (Cut mono).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.cut_mono`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.cut_mono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S and real a<=b, the cutoff at a is contained in the cutoff at b.

**Theorem 1.3 (Finite interval mass le).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.finite_interval_mass_le`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.finite_interval_mass_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a spectrum S, finite index set s and real a<=b, assume a<gamma(j)<=b for every j in s. Then the multiplicity sum over s is at most N(b)-N(a), with the lower endpoint excluded and the upper endpoint included.

**Definition 1.4 (UnitBin).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.unitBin`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Packet.unitBin` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For real H,t the unit-bin label is the natural floor of t-H.

**Definition 1.5 (BinSlice).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.binSlice`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Packet.binSlice` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a spectrum S, finite index set s, real H and natural k, the bin slice consists of those j in s whose unit-bin label at gamma(j) is k.

**Definition 1.6 (OccupiedBins).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.occupiedBins`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Packet.occupiedBins` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a spectrum S, finite index set s and real H, the occupied bin set is the finite image of s under the unit-bin labels.

**Definition 1.7 (BinMass).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.binMass`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Packet.binMass` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a spectrum S, finite index set s, real H and natural k, the bin mass is the sum of analytic multiplicities in the kth bin slice.

**Definition 1.8 (BinWeight).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.binWeight`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Packet.binWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a spectrum S, finite index set s, real H, real index weight w and natural k, the bin weight is the sum of w(j) over the kth bin slice.

**Theorem 1.9 (UnitBin bounds).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.unitBin_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.unitBin_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real H<=t and k=unitBin(H,t), the height lies in the half-open bin H+k<=t<H+k+1.

**Theorem 1.10 (BinWeight nonneg).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.binWeight_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.binWeight_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any spectrum, finite index set, real bin origin and natural bin label, the bin weight is nonnegative when every index weight in that finite set is nonnegative.

**Theorem 1.11 (UnitBin same parity separated).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.unitBin_same_parity_separated`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.unitBin_same_parity_separated` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If real x,y are at least H and have distinct unit-bin labels of the same parity relative to H, then their absolute difference is at least one.

**Theorem 1.12 (Angle separation from derivative).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.angle_separation_from_derivative`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.angle_separation_from_derivative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let H>=16 and let x,y belong to [H,U]. If a real angle function has derivative -1/(t squared+one quarter) at every point of [H,U], then the angular difference is at least the absolute height difference divided by 5U squared. The interval membership already implies H<=U.

**Theorem 1.13 (Norm sum of mem convexHull le).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.norm_sum_of_mem_convexHull_le`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.norm_sum_of_mem_convexHull_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite index type and a real seminormed vector space, let each v(i) belong to the convex hull of a specified set A(i). If every selection u(i) from A(i) has sum norm at most a real B, then the sum of v(i) also has norm at most B.

**Theorem 1.14 (Norm sum cluster averages le).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.norm_sum_cluster_averages_le`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.norm_sum_cluster_averages_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite index and finite fiber types in a real seminormed vector space, assume nonnegative weights summing to one in each fiber. If every selection of one vector from each fiber has sum norm at most B, the sum of the weighted fiber averages has norm at most B.

**Theorem 1.15 (Norm sq sum cluster averages le).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.norm_sq_sum_cluster_averages_le`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.norm_sq_sum_cluster_averages_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite index and finite fiber types in a real seminormed vector space, assume nonnegative normalized fiber weights and B>=0. If every one-vector-per-fiber selection has squared sum norm at most B, the sum of weighted fiber averages has squared norm at most B.

**Definition 1.16 (ExponentialPacket).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.exponentialPacket`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Packet.exponentialPacket` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite index type, real frequencies theta, complex coefficients c and real t, the exponential packet is the sum of c(j)exp(i theta(j)t).

**Definition 1.17 (ExponentialPacketDeriv).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.exponentialPacketDeriv`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Packet.exponentialPacketDeriv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite index type, real frequencies theta, complex coefficients c and real t, the derivative packet is the sum of c(j)(i theta(j))exp(i theta(j)t).

**Theorem 1.18 (ExponentialPacket hasDerivAt).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.exponentialPacket_hasDerivAt`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.exponentialPacket_hasDerivAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite frequency family and real t, its exponential packet has derivative given by the corresponding derivative packet.

**Theorem 1.19 (ExponentialPacket continuous).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.exponentialPacket_continuous`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.exponentialPacket_continuous` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every exponential packet with finitely many real frequencies and complex coefficients is continuous on the real line.

**Theorem 1.20 (ExponentialPacketDeriv continuous).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.exponentialPacketDeriv_continuous`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.exponentialPacketDeriv_continuous` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The derivative packet for every finite real-frequency family with complex coefficients is continuous on the real line.

**Theorem 1.21 (Separated exponential sample energy).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.separated_exponential_sample_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.separated_exponential_sample_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For natural J, let theta and c be real frequencies and complex coefficients indexed by the J labels. Assume delta>0, B>=0, frequencies at distinct labels separated by at least delta, and absolute frequencies at most B. For every natural N, the squared norm sum at n<N is at most 2(N+2 pi/delta)(1+B squared) times the squared coefficient norm sum.

**Theorem 1.22 (Separated exponential sample energy fintype).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.separated_exponential_sample_energy_fintype`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.separated_exponential_sample_energy_fintype` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite index type, real frequencies and complex coefficients, assume delta>0, B>=0, separation at least delta between distinct labels and absolute frequencies at most B. For every natural N, the squared sample norm sum is at most 2(N+2 pi/delta)(1+B squared) times the squared coefficient norm sum.

**Definition 1.23 (ComplexSample).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.complexSample`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Packet.complexSample` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a complex sequence f and natural N, its complex sample vector in Euclidean N-space has coordinates f(n) for n<N.

**Theorem 1.24 (ComplexSample norm sq).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.complexSample_norm_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.complexSample_norm_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every complex sequence and natural N, the squared sample-vector norm equals the sum of its squared complex norms over n<N.

**Theorem 1.25 (ComplexSample sum).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.complexSample_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.complexSample_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite family of complex sequences and natural N, the sample vector of their pointwise sum equals the sum of their sample vectors.

**Theorem 1.26 (ComplexSample smul).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.complexSample_smul`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.complexSample_smul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real scalar r, complex sequence f and natural N, sampling r times f equals r times the sample vector of f.

**Theorem 1.27 (Averaged separated exponential sample energy).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.averaged_separated_exponential_sample_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.averaged_separated_exponential_sample_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let finitely many clusters have finite fibers, arbitrary real amplitudes A(i), unit complex phases u(i,j) and nonnegative normalized fiber weights w(i,j). Assume delta>0, B>=0, absolute real frequencies at most B, and separation at least delta for every choice of one frequency per cluster. Then for every natural N the squared sample norm sum of the weighted packet is at most 2(N+2 pi/delta)(1+B squared) times sum_i A(i) squared.

**Theorem 1.28 (Clustered exponential sample energy).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.clustered_exponential_sample_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.clustered_exponential_sample_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let finitely many finite clusters have real frequencies and nonzero complex coefficients, with strictly positive total coefficient norm in each cluster. Assume delta>0, B>=0, absolute frequencies at most B and separation at least delta between every one-per-cluster selection. For every natural N the squared sample norm sum is at most 2(N+2 pi/delta)(1+B squared) times the sum over clusters of their total coefficient norms squared.

**Theorem 1.29 (Finset clustered sample energy).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.finset_clustered_sample_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.finset_clustered_sample_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let s be any finite index set with natural bin labels, real frequencies and nonzero complex coefficients. Assume delta>0, B>=0, absolute frequencies at most B and separation at least delta between indices of different bins. For every natural N, the squared sample norm sum is at most 2(N+2 pi/delta)(1+B squared) times the sum over occupied bins of the total coefficient norm in the bin squared.

**Definition 1.30 (ClusterMassEnergy).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.clusterMassEnergy`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Packet.clusterMassEnergy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite index set s with natural bin labels and complex coefficients, the cluster mass energy is the sum over occupied bins of the squared total coefficient norm in each bin.

**Theorem 1.31 (ClusterMassEnergy mono).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.clusterMassEnergy_mono`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.clusterMassEnergy_mono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite index sets s contained in t, any common natural bin labels and common complex coefficients, the cluster mass energy on s is at most that on t.

**Theorem 1.32 (Two parity clustered sample energy).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.two_parity_clustered_sample_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.two_parity_clustered_sample_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let s be a finite index set with natural bin labels, real frequencies and nonzero complex coefficients. Assume delta>0, B>=0, absolute frequencies at most B and separation at least delta only between distinct bins of the same parity. For every natural N the squared sample norm sum is at most 8(N+2 pi/delta)(1+B squared) times the cluster mass energy.

**Definition 1.33 (BinEnergyMajorant).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.binEnergyMajorant`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Packet.binEnergyMajorant` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For natural k>=16, the bin majorant is log(k+3) squared divided by k squared. For k<16 it is zero.

**Theorem 1.34 (BinEnergyMajorant nonneg).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.binEnergyMajorant_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.binEnergyMajorant_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bin majorant is nonnegative for every natural k.

**Theorem 1.35 (Summable binEnergyMajorant).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.summable_binEnergyMajorant`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.summable_binEnergyMajorant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sequence of bin majorants is summable over the natural numbers.

**Theorem 1.36 (Local count absolute bin weight).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.local_count_absolute_bin_weight`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.local_count_absolute_bin_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S satisfying the local count estimate, there exists a real A>=1 such that for every finite index set s, real weight w and natural k>=16, if w(j)<=m(j)/gamma(j) for all j in s, its kth absolute-bin weight is at most 2A log(k+3)/k.

**Theorem 1.37 (Local count absolute bin energy).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.local_count_absolute_bin_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.local_count_absolute_bin_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S satisfying the local count estimate, there exists A>=1 such that every finite index set with gamma(j)>=16 and weights between zero and m(j)/gamma(j) has squared-bin-weight sum at most 4A squared times the majorant sum over its occupied absolute bins.

**Definition 1.38 (BinEnergyTail).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.binEnergyTail`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Packet.binEnergyTail` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For natural K, the bin-energy tail is the convergent real series sum_(k>=0) binEnergyMajorant(k+K).

**Theorem 1.39 (BinEnergyTail nonneg).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.binEnergyTail_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.binEnergyTail_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bin-energy tail is nonnegative for every natural cutoff K.

**Theorem 1.40 (BinEnergyTail tendsto zero).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.binEnergyTail_tendsto_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.binEnergyTail_tendsto_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bin-energy tail tends to zero as the natural cutoff tends to infinity.

**Theorem 1.41 (Finite binEnergyMajorant le tail).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.finite_binEnergyMajorant_le_tail`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.finite_binEnergyMajorant_le_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite set b of natural labels and natural K, if each label in b is at least K, the sum of its bin majorants is at most the bin-energy tail at K.

**Theorem 1.42 (Occupied absolute bin ge).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.occupied_absolute_bin_ge`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.occupied_absolute_bin_ge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a spectrum S, finite index set s and natural K, if gamma(j)>=K for every j in s then every occupied absolute unit-bin label is at least K.

**Theorem 1.43 (Local count absolute bin energy tail).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.local_count_absolute_bin_energy_tail`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.local_count_absolute_bin_energy_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S satisfying the local count estimate, there exists A>=1 such that for every natural K>=16 and finite index set with gamma(j)>=K, and every weight between zero and m(j)/gamma(j), the squared-bin-weight sum is at most 4A squared times the bin-energy tail at K.

**Theorem 1.44 (Paired real sum sample energy).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.paired_real_sum_sample_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.paired_real_sum_sample_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite index set, real frequencies, complex coefficients and natural N, the squared real sample sum of twice the real part of the exponential packet is at most four times the squared complex norm sample sum.

**Theorem 1.45 (Local count paired finite tail).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.local_count_paired_finite_tail`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.local_count_paired_finite_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let S satisfy the local count estimate and let theta be a real angle function with absolute value at most 1/t and derivative -1/(t squared+one quarter) at every positive t. There exists C>=0 such that for natural K>=16 and natural N, real U>=K with U squared<=N, and any finite packet supported in [K,U] with nonzero complex coefficients of norm at most m(j)/gamma(j), its paired real square mean is at most C times the bin-energy tail at K. The height and sample-size inequalities imply N>=1.

**Theorem 1.46 (Norm a le inv).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.norm_a_le_inv`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.norm_a_le_inv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive real t, the norm of the Cayley amplitude a(t) is at most 1/t.

**Definition 1.47 (SpectrumCoefficient).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumCoefficient`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumCoefficient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a spectrum S and index j, the complex spectral coefficient is m(j)a(gamma(j)).

**Theorem 1.48 (SpectrumCoefficient ne zero).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumCoefficient_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumCoefficient_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive-ordinate spectrum S and index j, its complex spectral coefficient is nonzero.

**Theorem 1.49 (SpectrumCoefficient norm le).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumCoefficient_norm_le`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumCoefficient_norm_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S and index j, the norm of its spectral coefficient is at most m(j)/gamma(j).

**Theorem 1.50 (SpectrumCoefficient norm sq).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumCoefficient_norm_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumCoefficient_norm_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S and index j, the squared norm of its coefficient equals m(j) squared divided by D(gamma(j)).

**Theorem 1.51 (Packet difference eq sum).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.packet_difference_eq_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.packet_difference_eq_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S, real T<=U and natural n, p(U,n)-p(T,n) is the kernel sum over the finite band T<gamma(j)<=U.

**Theorem 1.52 (Finite kernel sum eq paired exponential).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.finite_kernel_sum_eq_paired_exponential`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.finite_kernel_sum_eq_paired_exponential` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S, finite index set s and natural n, its real kernel sum equals twice the real part of the corresponding exponential packet with the actual Cayley angles and coefficients.

**Theorem 1.53 (Packet difference meanSquare le tail).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.packet_difference_meanSquare_le_tail`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.packet_difference_meanSquare_le_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S satisfying the local count estimate, there exists C>=0 such that for natural K>=16 and natural N and real K<=T<=U with U squared<=N, the square mean of p(U)-p(T) is at most C times the bin-energy tail at K. The height and sample-size inequalities imply N>=1. C is independent of K,N,T,U.

**Definition 1.54 (SpectrumDiagonal).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumDiagonal`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumDiagonal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a spectrum S and index j, its paired diagonal energy is twice m(j) squared divided by D(gamma(j)).

**Theorem 1.55 (SpectrumDiagonal nonneg).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumDiagonal_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumDiagonal_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every paired diagonal energy is nonnegative.

**Theorem 1.56 (SpectrumDiagonal eq norm sq).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumDiagonal_eq_norm_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumDiagonal_eq_norm_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S and index j, its paired diagonal energy equals twice the squared norm of its complex spectral coefficient.

**Theorem 1.57 (Finite spectrumDiagonal le cluster energy).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.finite_spectrumDiagonal_le_cluster_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.finite_spectrumDiagonal_le_cluster_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S and finite index set s, its paired diagonal energy sum is at most twice its cluster mass energy using the absolute unit-bin labels and its spectral coefficients.

**Theorem 1.58 (Finite spectrumDiagonal tail le).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.finite_spectrumDiagonal_tail_le`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.finite_spectrumDiagonal_tail_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S satisfying the local count estimate, there exists A>=1 such that every finite set of indices with ordinates at least a natural K>=16 has paired diagonal energy sum at most 8A squared times the bin-energy tail at K.

**Theorem 1.59 (SpectrumDiagonal summable).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumDiagonal_summable`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumDiagonal_summable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S satisfying the local count estimate, its paired squared-multiplicity diagonal energy is summable over the complete spectrum.

## References

- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.angle_separation_from_derivative`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.averaged_separated_exponential_sample_energy`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.binEnergyMajorant`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.binEnergyMajorant_nonneg`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.binEnergyTail`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.binEnergyTail_nonneg`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.binEnergyTail_tendsto_zero`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.binMass`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.binSlice`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.binWeight`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.binWeight_nonneg`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.clusterMassEnergy`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.clusterMassEnergy_mono`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.clustered_exponential_sample_energy`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.complexSample`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.complexSample_norm_sq`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.complexSample_smul`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.complexSample_sum`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.cut_mono`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.exponentialPacket`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.exponentialPacketDeriv`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.exponentialPacketDeriv_continuous`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.exponentialPacket_continuous`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.exponentialPacket_hasDerivAt`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.finite_binEnergyMajorant_le_tail`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.finite_interval_mass_le`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.finite_kernel_sum_eq_paired_exponential`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.finite_spectrumDiagonal_le_cluster_energy`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.finite_spectrumDiagonal_tail_le`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.finset_clustered_sample_energy`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.local_count_absolute_bin_energy`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.local_count_absolute_bin_energy_tail`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.local_count_absolute_bin_weight`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.local_count_paired_finite_tail`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.mem_cut`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.norm_a_le_inv`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.norm_sq_sum_cluster_averages_le`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.norm_sum_cluster_averages_le`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.norm_sum_of_mem_convexHull_le`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.occupiedBins`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.occupied_absolute_bin_ge`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.packet_difference_eq_sum`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.packet_difference_meanSquare_le_tail`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.paired_real_sum_sample_energy`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.separated_exponential_sample_energy`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.separated_exponential_sample_energy_fintype`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumCoefficient`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumCoefficient_ne_zero`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumCoefficient_norm_le`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumCoefficient_norm_sq`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumDiagonal`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumDiagonal_eq_norm_sq`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumDiagonal_nonneg`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.spectrumDiagonal_summable`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.summable_binEnergyMajorant`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.two_parity_clustered_sample_energy`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.unitBin`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.unitBin_bounds`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Packet.unitBin_same_parity_separated`
- Dependency: [D5/S3/Analytic/Oscillation/GaussianSpectrum](../../../Analytic/Oscillation/GaussianSpectrum.md)
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Angle](Angle.md)
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Sampling](Sampling.md)
- Dependency: [D5/S3/Zeros/Repulsion/SeparatedCauchyGram](../../../Zeros/Repulsion/SeparatedCauchyGram.md)
