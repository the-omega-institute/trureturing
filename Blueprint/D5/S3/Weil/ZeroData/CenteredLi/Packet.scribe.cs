using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZeroData.CenteredLi;

internal sealed class PacketDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/ZeroData/CenteredLi/Packet.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Local zero counts and clustered exponential estimates control complete moving Li packets.",
        H("Clustered Li packets without a spacing assumption"),
        Blocks(
            Paragraph(Text("All packets retain the original complex coefficient phases and the spectrum multiplicities. Unit bins separate by parity only between bins; no separation is required inside a bin. The constants below depend on the spectrum and its local counting bound, and never on the finite packet or sample-size parameters.")),
            Describe.Lean(
                DescribeId.Create("mem-cut"),
                DeclarationHandle.Create(Prefix + "mem_cut"),
                H("Mem cut"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every positive-ordinate spectrum S, real T and index j, membership in the inclusive cutoff at T is equivalent to gamma(j)<=T."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cut-mono"),
                DeclarationHandle.Create(Prefix + "cut_mono"),
                H("Cut mono"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S and real a<=b, the cutoff at a is contained in the cutoff at b."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-interval-mass-le"),
                DeclarationHandle.Create(Prefix + "finite_interval_mass_le"),
                H("Finite interval mass le"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a spectrum S, finite index set s and real a<=b, assume a<gamma(j)<=b for every j in s. Then the multiplicity sum over s is at most N(b)-N(a), with the lower endpoint excluded and the upper endpoint included."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("unitbin"),
                DeclarationHandle.Create(Prefix + "unitBin"),
                H("UnitBin"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For real H,t the unit-bin label is the natural floor of t-H."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("binslice"),
                DeclarationHandle.Create(Prefix + "binSlice"),
                H("BinSlice"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a spectrum S, finite index set s, real H and natural k, the bin slice consists of those j in s whose unit-bin label at gamma(j) is k."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("occupiedbins"),
                DeclarationHandle.Create(Prefix + "occupiedBins"),
                H("OccupiedBins"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a spectrum S, finite index set s and real H, the occupied bin set is the finite image of s under the unit-bin labels."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("binmass"),
                DeclarationHandle.Create(Prefix + "binMass"),
                H("BinMass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a spectrum S, finite index set s, real H and natural k, the bin mass is the sum of analytic multiplicities in the kth bin slice."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("binweight"),
                DeclarationHandle.Create(Prefix + "binWeight"),
                H("BinWeight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a spectrum S, finite index set s, real H, real index weight w and natural k, the bin weight is the sum of w(j) over the kth bin slice."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("unitbin-bounds"),
                DeclarationHandle.Create(Prefix + "unitBin_bounds"),
                H("UnitBin bounds"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For real H<=t and k=unitBin(H,t), the height lies in the half-open bin H+k<=t<H+k+1."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binweight-nonneg"),
                DeclarationHandle.Create(Prefix + "binWeight_nonneg"),
                H("BinWeight nonneg"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For any spectrum, finite index set, real bin origin and natural bin label, the bin weight is nonnegative when every index weight in that finite set is nonnegative."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("unitbin-same-parity-separated"),
                DeclarationHandle.Create(Prefix + "unitBin_same_parity_separated"),
                H("UnitBin same parity separated"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If real x,y are at least H and have distinct unit-bin labels of the same parity relative to H, then their absolute difference is at least one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("angle-separation-from-derivative"),
                DeclarationHandle.Create(Prefix + "angle_separation_from_derivative"),
                H("Angle separation from derivative"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let H>=16 and let x,y belong to [H,U]. If a real angle function has derivative -1/(t squared+one quarter) at every point of [H,U], then the angular difference is at least the absolute height difference divided by 5U squared. The interval membership already implies H<=U."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("norm-sum-of-mem-convexhull-le"),
                DeclarationHandle.Create(Prefix + "norm_sum_of_mem_convexHull_le"),
                H("Norm sum of mem convexHull le"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a finite index type and a real seminormed vector space, let each v(i) belong to the convex hull of a specified set A(i). If every selection u(i) from A(i) has sum norm at most a real B, then the sum of v(i) also has norm at most B."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("norm-sum-cluster-averages-le"),
                DeclarationHandle.Create(Prefix + "norm_sum_cluster_averages_le"),
                H("Norm sum cluster averages le"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For finite index and finite fiber types in a real seminormed vector space, assume nonnegative weights summing to one in each fiber. If every selection of one vector from each fiber has sum norm at most B, the sum of the weighted fiber averages has norm at most B."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("norm-sq-sum-cluster-averages-le"),
                DeclarationHandle.Create(Prefix + "norm_sq_sum_cluster_averages_le"),
                H("Norm sq sum cluster averages le"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For finite index and finite fiber types in a real seminormed vector space, assume nonnegative normalized fiber weights and B>=0. If every one-vector-per-fiber selection has squared sum norm at most B, the sum of weighted fiber averages has squared norm at most B."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exponentialpacket"),
                DeclarationHandle.Create(Prefix + "exponentialPacket"),
                H("ExponentialPacket"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a finite index type, real frequencies theta, complex coefficients c and real t, the exponential packet is the sum of c(j)exp(i theta(j)t)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("exponentialpacketderiv"),
                DeclarationHandle.Create(Prefix + "exponentialPacketDeriv"),
                H("ExponentialPacketDeriv"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a finite index type, real frequencies theta, complex coefficients c and real t, the derivative packet is the sum of c(j)(i theta(j))exp(i theta(j)t)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("exponentialpacket-hasderivat"),
                DeclarationHandle.Create(Prefix + "exponentialPacket_hasDerivAt"),
                H("ExponentialPacket hasDerivAt"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every finite frequency family and real t, its exponential packet has derivative given by the corresponding derivative packet."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exponentialpacket-continuous"),
                DeclarationHandle.Create(Prefix + "exponentialPacket_continuous"),
                H("ExponentialPacket continuous"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every exponential packet with finitely many real frequencies and complex coefficients is continuous on the real line."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exponentialpacketderiv-continuous"),
                DeclarationHandle.Create(Prefix + "exponentialPacketDeriv_continuous"),
                H("ExponentialPacketDeriv continuous"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The derivative packet for every finite real-frequency family with complex coefficients is continuous on the real line."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("separated-exponential-sample-energy"),
                DeclarationHandle.Create(Prefix + "separated_exponential_sample_energy"),
                H("Separated exponential sample energy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For natural J, let theta and c be real frequencies and complex coefficients indexed by the J labels. Assume delta>0, B>=0, frequencies at distinct labels separated by at least delta, and absolute frequencies at most B. For every natural N, the squared norm sum at n<N is at most 2(N+2 pi/delta)(1+B squared) times the squared coefficient norm sum."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("separated-exponential-sample-energy-fintype"),
                DeclarationHandle.Create(Prefix + "separated_exponential_sample_energy_fintype"),
                H("Separated exponential sample energy fintype"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For any finite index type, real frequencies and complex coefficients, assume delta>0, B>=0, separation at least delta between distinct labels and absolute frequencies at most B. For every natural N, the squared sample norm sum is at most 2(N+2 pi/delta)(1+B squared) times the squared coefficient norm sum."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("complexsample"),
                DeclarationHandle.Create(Prefix + "complexSample"),
                H("ComplexSample"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a complex sequence f and natural N, its complex sample vector in Euclidean N-space has coordinates f(n) for n<N."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("complexsample-norm-sq"),
                DeclarationHandle.Create(Prefix + "complexSample_norm_sq"),
                H("ComplexSample norm sq"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every complex sequence and natural N, the squared sample-vector norm equals the sum of its squared complex norms over n<N."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("complexsample-sum"),
                DeclarationHandle.Create(Prefix + "complexSample_sum"),
                H("ComplexSample sum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a finite family of complex sequences and natural N, the sample vector of their pointwise sum equals the sum of their sample vectors."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("complexsample-smul"),
                DeclarationHandle.Create(Prefix + "complexSample_smul"),
                H("ComplexSample smul"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real scalar r, complex sequence f and natural N, sampling r times f equals r times the sample vector of f."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("averaged-separated-exponential-sample-energy"),
                DeclarationHandle.Create(Prefix + "averaged_separated_exponential_sample_energy"),
                H("Averaged separated exponential sample energy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let finitely many clusters have finite fibers, arbitrary real amplitudes A(i), unit complex phases u(i,j) and nonnegative normalized fiber weights w(i,j). Assume delta>0, B>=0, absolute real frequencies at most B, and separation at least delta for every choice of one frequency per cluster. Then for every natural N the squared sample norm sum of the weighted packet is at most 2(N+2 pi/delta)(1+B squared) times sum_i A(i) squared."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("clustered-exponential-sample-energy"),
                DeclarationHandle.Create(Prefix + "clustered_exponential_sample_energy"),
                H("Clustered exponential sample energy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let finitely many finite clusters have real frequencies and nonzero complex coefficients, with strictly positive total coefficient norm in each cluster. Assume delta>0, B>=0, absolute frequencies at most B and separation at least delta between every one-per-cluster selection. For every natural N the squared sample norm sum is at most 2(N+2 pi/delta)(1+B squared) times the sum over clusters of their total coefficient norms squared."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finset-clustered-sample-energy"),
                DeclarationHandle.Create(Prefix + "finset_clustered_sample_energy"),
                H("Finset clustered sample energy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let s be any finite index set with natural bin labels, real frequencies and nonzero complex coefficients. Assume delta>0, B>=0, absolute frequencies at most B and separation at least delta between indices of different bins. For every natural N, the squared sample norm sum is at most 2(N+2 pi/delta)(1+B squared) times the sum over occupied bins of the total coefficient norm in the bin squared."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("clustermassenergy"),
                DeclarationHandle.Create(Prefix + "clusterMassEnergy"),
                H("ClusterMassEnergy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a finite index set s with natural bin labels and complex coefficients, the cluster mass energy is the sum over occupied bins of the squared total coefficient norm in each bin."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("clustermassenergy-mono"),
                DeclarationHandle.Create(Prefix + "clusterMassEnergy_mono"),
                H("ClusterMassEnergy mono"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For finite index sets s contained in t, any common natural bin labels and common complex coefficients, the cluster mass energy on s is at most that on t."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("two-parity-clustered-sample-energy"),
                DeclarationHandle.Create(Prefix + "two_parity_clustered_sample_energy"),
                H("Two parity clustered sample energy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let s be a finite index set with natural bin labels, real frequencies and nonzero complex coefficients. Assume delta>0, B>=0, absolute frequencies at most B and separation at least delta only between distinct bins of the same parity. For every natural N the squared sample norm sum is at most 8(N+2 pi/delta)(1+B squared) times the cluster mass energy."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binenergymajorant"),
                DeclarationHandle.Create(Prefix + "binEnergyMajorant"),
                H("BinEnergyMajorant"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For natural k>=16, the bin majorant is log(k+3) squared divided by k squared. For k<16 it is zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("binenergymajorant-nonneg"),
                DeclarationHandle.Create(Prefix + "binEnergyMajorant_nonneg"),
                H("BinEnergyMajorant nonneg"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The bin majorant is nonnegative for every natural k."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("summable-binenergymajorant"),
                DeclarationHandle.Create(Prefix + "summable_binEnergyMajorant"),
                H("Summable binEnergyMajorant"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The sequence of bin majorants is summable over the natural numbers."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("local-count-absolute-bin-weight"),
                DeclarationHandle.Create(Prefix + "local_count_absolute_bin_weight"),
                H("Local count absolute bin weight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S satisfying the local count estimate, there exists a real A>=1 such that for every finite index set s, real weight w and natural k>=16, if w(j)<=m(j)/gamma(j) for all j in s, its kth absolute-bin weight is at most 2A log(k+3)/k."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("local-count-absolute-bin-energy"),
                DeclarationHandle.Create(Prefix + "local_count_absolute_bin_energy"),
                H("Local count absolute bin energy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S satisfying the local count estimate, there exists A>=1 such that every finite index set with gamma(j)>=16 and weights between zero and m(j)/gamma(j) has squared-bin-weight sum at most 4A squared times the majorant sum over its occupied absolute bins."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binenergytail"),
                DeclarationHandle.Create(Prefix + "binEnergyTail"),
                H("BinEnergyTail"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For natural K, the bin-energy tail is the convergent real series sum_(k>=0) binEnergyMajorant(k+K)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("binenergytail-nonneg"),
                DeclarationHandle.Create(Prefix + "binEnergyTail_nonneg"),
                H("BinEnergyTail nonneg"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The bin-energy tail is nonnegative for every natural cutoff K."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binenergytail-tendsto-zero"),
                DeclarationHandle.Create(Prefix + "binEnergyTail_tendsto_zero"),
                H("BinEnergyTail tendsto zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The bin-energy tail tends to zero as the natural cutoff tends to infinity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-binenergymajorant-le-tail"),
                DeclarationHandle.Create(Prefix + "finite_binEnergyMajorant_le_tail"),
                H("Finite binEnergyMajorant le tail"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every finite set b of natural labels and natural K, if each label in b is at least K, the sum of its bin majorants is at most the bin-energy tail at K."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("occupied-absolute-bin-ge"),
                DeclarationHandle.Create(Prefix + "occupied_absolute_bin_ge"),
                H("Occupied absolute bin ge"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a spectrum S, finite index set s and natural K, if gamma(j)>=K for every j in s then every occupied absolute unit-bin label is at least K."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("local-count-absolute-bin-energy-tail"),
                DeclarationHandle.Create(Prefix + "local_count_absolute_bin_energy_tail"),
                H("Local count absolute bin energy tail"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S satisfying the local count estimate, there exists A>=1 such that for every natural K>=16 and finite index set with gamma(j)>=K, and every weight between zero and m(j)/gamma(j), the squared-bin-weight sum is at most 4A squared times the bin-energy tail at K."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("paired-real-sum-sample-energy"),
                DeclarationHandle.Create(Prefix + "paired_real_sum_sample_energy"),
                H("Paired real sum sample energy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every finite index set, real frequencies, complex coefficients and natural N, the squared real sample sum of twice the real part of the exponential packet is at most four times the squared complex norm sample sum."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("local-count-paired-finite-tail"),
                DeclarationHandle.Create(Prefix + "local_count_paired_finite_tail"),
                H("Local count paired finite tail"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let S satisfy the local count estimate and let theta be a real angle function with absolute value at most 1/t and derivative -1/(t squared+one quarter) at every positive t. There exists C>=0 such that for natural K>=16 and natural N, real U>=K with U squared<=N, and any finite packet supported in [K,U] with nonzero complex coefficients of norm at most m(j)/gamma(j), its paired real square mean is at most C times the bin-energy tail at K. The height and sample-size inequalities imply N>=1."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("norm-a-le-inv"),
                DeclarationHandle.Create(Prefix + "norm_a_le_inv"),
                H("Norm a le inv"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every positive real t, the norm of the Cayley amplitude a(t) is at most 1/t."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spectrumcoefficient"),
                DeclarationHandle.Create(Prefix + "spectrumCoefficient"),
                H("SpectrumCoefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a spectrum S and index j, the complex spectral coefficient is m(j)a(gamma(j))."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("spectrumcoefficient-ne-zero"),
                DeclarationHandle.Create(Prefix + "spectrumCoefficient_ne_zero"),
                H("SpectrumCoefficient ne zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every positive-ordinate spectrum S and index j, its complex spectral coefficient is nonzero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spectrumcoefficient-norm-le"),
                DeclarationHandle.Create(Prefix + "spectrumCoefficient_norm_le"),
                H("SpectrumCoefficient norm le"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S and index j, the norm of its spectral coefficient is at most m(j)/gamma(j)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spectrumcoefficient-norm-sq"),
                DeclarationHandle.Create(Prefix + "spectrumCoefficient_norm_sq"),
                H("SpectrumCoefficient norm sq"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S and index j, the squared norm of its coefficient equals m(j) squared divided by D(gamma(j))."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("packet-difference-eq-sum"),
                DeclarationHandle.Create(Prefix + "packet_difference_eq_sum"),
                H("Packet difference eq sum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S, real T<=U and natural n, p(U,n)-p(T,n) is the kernel sum over the finite band T<gamma(j)<=U."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-kernel-sum-eq-paired-exponential"),
                DeclarationHandle.Create(Prefix + "finite_kernel_sum_eq_paired_exponential"),
                H("Finite kernel sum eq paired exponential"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S, finite index set s and natural n, its real kernel sum equals twice the real part of the corresponding exponential packet with the actual Cayley angles and coefficients."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("packet-difference-meansquare-le-tail"),
                DeclarationHandle.Create(Prefix + "packet_difference_meanSquare_le_tail"),
                H("Packet difference meanSquare le tail"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S satisfying the local count estimate, there exists C>=0 such that for natural K>=16 and natural N and real K<=T<=U with U squared<=N, the square mean of p(U)-p(T) is at most C times the bin-energy tail at K. The height and sample-size inequalities imply N>=1. C is independent of K,N,T,U."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spectrumdiagonal"),
                DeclarationHandle.Create(Prefix + "spectrumDiagonal"),
                H("SpectrumDiagonal"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a spectrum S and index j, its paired diagonal energy is twice m(j) squared divided by D(gamma(j))."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("spectrumdiagonal-nonneg"),
                DeclarationHandle.Create(Prefix + "spectrumDiagonal_nonneg"),
                H("SpectrumDiagonal nonneg"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every paired diagonal energy is nonnegative."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spectrumdiagonal-eq-norm-sq"),
                DeclarationHandle.Create(Prefix + "spectrumDiagonal_eq_norm_sq"),
                H("SpectrumDiagonal eq norm sq"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S and index j, its paired diagonal energy equals twice the squared norm of its complex spectral coefficient."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-spectrumdiagonal-le-cluster-energy"),
                DeclarationHandle.Create(Prefix + "finite_spectrumDiagonal_le_cluster_energy"),
                H("Finite spectrumDiagonal le cluster energy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S and finite index set s, its paired diagonal energy sum is at most twice its cluster mass energy using the absolute unit-bin labels and its spectral coefficients."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-spectrumdiagonal-tail-le"),
                DeclarationHandle.Create(Prefix + "finite_spectrumDiagonal_tail_le"),
                H("Finite spectrumDiagonal tail le"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S satisfying the local count estimate, there exists A>=1 such that every finite set of indices with ordinates at least a natural K>=16 has paired diagonal energy sum at most 8A squared times the bin-energy tail at K."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spectrumdiagonal-summable"),
                DeclarationHandle.Create(Prefix + "spectrumDiagonal_summable"),
                H("SpectrumDiagonal summable"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S satisfying the local count estimate, its paired squared-multiplicity diagonal energy is summable over the complete spectrum."))),
                DescribeRole.Theorem))));
}
