using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Wigner;

internal sealed class GaussianPacketsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/Wigner/GaussianPackets.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Position Gaussian packet overlaps and their cross Wigner transforms.",
        H("GaussianPackets"),
        Blocks(
            Entry("packet", "packet", "Packet",
                "The real normalized vacuum wavefunction at displacement a is pi to the power minus one quarter times exp(-(x-a)²/2).", DescribeRole.Definition),
            Entry("wigner", "wigner", "Wigner",
                "For a complex position kernel K, at (q,p) the Wigner transform is the integral of exp(i p u) K(q-u/2,q+u/2) over real u, divided by 2 pi. This is half the source W in real quadrature coordinates and uses dq dp.", DescribeRole.Definition),
            Entry("crosskernel", "crossKernel", "Cross Kernel",
                "The cross kernel at (x,y) is the real product of the packet at center a evaluated at x and the packet at center b evaluated at y, embedded in the complex numbers.", DescribeRole.Definition),
            Entry("packet-overlap", "packet_overlap", "Packet overlap",
                "The integral of the product of two packets equals exp(-(a-b)²/4).", DescribeRole.Theorem),
            Entry("gaussian-fourier", "gaussian_fourier", "Gaussian fourier",
                "For positive b, the angular Fourier integral of exp(-b u²) at frequency t is sqrt(pi/b) exp(-t²/(4b)).", DescribeRole.Theorem),
            Entry("wigner-crosskernel", "wigner_crossKernel", "Wigner cross Kernel",
                "The cross Wigner function is a Gaussian centered at the midpoint in position, times the oscillatory relative-center phase, divided by pi.", DescribeRole.Theorem),
            Entry("integrable-cross-integrand", "integrable_cross_integrand", "Integrable cross integrand",
                "The relative-coordinate Fourier integrand for every pair of packets is integrable.", DescribeRole.Theorem),
            Entry("purekernel", "pureKernel", "Pure Kernel",
                "The position kernel of a complex wavefunction is its value at x times the conjugate of its value at y.", DescribeRole.Definition),
            Entry("integrable-packet-sum-integrand", "integrable_packet_sum_integrand", "Integrable packet sum integrand",
                "Every finite packet sum has an integrable relative-coordinate Wigner integrand.", DescribeRole.Theorem),
            Entry("wigner-packet-sum", "wigner_packet_sum", "Wigner packet sum",
                "The Wigner transform of a real-scaled finite sum of packets is the sum of all ordered cross Wigner functions times the square of the scaling.", DescribeRole.Theorem),
            Entry("wigner-packet-sum-real", "wigner_packet_sum_real", "Wigner packet sum real",
                "The ordered cross functions pair by complex conjugation, giving a real Wigner transform pointwise.", DescribeRole.Theorem),
            Entry("memlp-packet", "memLp_packet", "Mem Lp packet",
                "Each packet belongs to Lebesgue complex L².", DescribeRole.Theorem),
            Entry("packetvector", "packetVector", "Packet Vector",
                "The packet as an element of complex Lebesgue L².", DescribeRole.Definition),
            Entry("inner-packetvector", "inner_packetVector", "Inner packet Vector",
                "The inner product of two packet vectors is their Gaussian overlap.", DescribeRole.Theorem),
            new DocumentBlock.Section(H("Instability of structured pure-state measurements"), Blocks(
                Paragraph(Text(
                    "Let Uⱼ be fixed complex-linear unitaries on L²(X,μ) and measure only"
                    + " the moduli |Uⱼf|. Uniform stability means the distance min_{|ζ|=1}"
                    + " ‖f−ζg‖₂ is controlled by a constant times the largest measured L²"
                    + " modulus discrepancy for every f,g. Liehr, Omer, Pineau and Taylor"
                    + " prove two-setting uniqueness, five-setting stability and two-setting"
                    + " instability. They ask whether three or four arbitrary settings are"
                    + " enough.")),
                Paragraph(Text("Source and related results in "),
                    Ref("D5/L/ProcessReconstruction/liehromerpineautaylor2026purestate"), Text(".")),
                Paragraph(Text(
                    "Partition m settings into two nonempty groups. For each group G,"
                    + " assume unit vectors wₙ and measurable sets Eⱼ,ₙ for j∈G such that the"
                    + " sets are pairwise disjoint in n for each j and ‖1_(Eⱼ,ₙ)^c Uⱼwₙ‖₂→0."
                    + " Choose N vectors aᵣ from the first group and N vectors bₛ from the"
                    + " second with every squared tail at most 1/N. For a setting in the first"
                    + " group, the total squared mass of Uⱼbₛ inside the disjoint capture sets"
                    + " of the first group is at most one for each s. The symmetric statement"
                    + " holds in the second group. Thus the wrong-support mass summed over all"
                    + " pairs and settings is at most mN, and some pair a,b has a sum at most"
                    + " m/N.")),
                Paragraph(Text(
                    "For the chosen pair, split at the capture set in each measurement. The"
                    + " squared L² norm of the pointwise minimum of the two moduli is at most"
                    + " (m+1)/N. The same split in one setting gives |⟨a,b⟩|≤(√m+1)/√N by"
                    + " Cauchy–Schwarz. Orthogonalize b against a to get b′ with ‖b′−b‖₂≤√2"
                    + " |⟨a,b⟩|. The sign pair f=(a+b′)/√2 and g=(a−b′)/√2 is orthonormal. Use"
                    + " ||z+w|−|z−w||≤2min(|z|,|w|) and the 1-Lipschitz modulus map. The"
                    + " largest modulus discrepancy is O(N⁻¹ᐟ²) while the phase distance is"
                    + " √2.")),
                Paragraph(Text(
                    "Every singleton on infinite-dimensional L² localizes using inverse"
                    + " images of normalized indicators on infinitely many disjoint sets of"
                    + " finite positive measure. A finite collection of unitaries in the"
                    + " norm-closed algebra generated by Weyl translations, metaplectic"
                    + " operators, bounded uniformly continuous position multipliers and"
                    + " compact operators jointly localizes on L²(R). Approximate each setting"
                    + " by finite linear combinations of words with operator-norm error ≤1/n."
                    + " A word containing a compact factor is compact. Every other word sends"
                    + " a fixed packet displaced by z to one displaced by S z up to a scalar"
                    + " phase, with S symplectic and profiles in a precompact subset of L²."
                    + " This follows by commuting Weyl translations through the factors. For a"
                    + " multiplier the translated symbols have a uniform bound and modulus of"
                    + " continuity, hence compact-interval subsequential convergence."
                    + " Approximation of the precompact profiles on bounded intervals controls"
                    + " the tails and preserves precompactness under multiplication.")),
                Paragraph(Text(
                    "Choose a nonzero ray direction v outside the countably many lines"
                    + " where the position component of S v vanishes for any word used in the"
                    + " approximants. Along W(tv) the packets converge weakly to zero, by"
                    + " separation of translations or the Riemann–Lebesgue lemma. Thus compact"
                    + " words vanish in norm. At each step use finitely many capture intervals"
                    + " centered at t times the corresponding nonzero position components."
                    + " Choose each radius so tails from that finite approximation have norm"
                    + " ≤1/n, then choose t large enough that these intervals avoid all the"
                    + " earlier intervals for their settings and the compact words have norm"
                    + " ≤1/n. The total norm outside the capture sets is ≤3/n. Common right"
                    + " multiplication within one group preserves localization by applying its"
                    + " adjoint to the input sequence. Consequently the criterion applies to a"
                    + " triple having two settings of this form and to a quadruple when it can"
                    + " be partitioned into two such pairs.")),
                Paragraph(Text(
                    "There are also near collisions in the supremum over all"
                    + " fractional-Fourier angles. Use 2N coherent packets with centers R wᵢ"
                    + " and wᵢ=(2ⁱ,4ⁱ). Every pairwise difference has distinct slope 2ⁱ+2ʲ."
                    + " Thus for ℓ_θ(q,p)=q cos θ+p sin θ there is a δ_N>0 such that at most"
                    + " one pair difference has projected absolute value less than δ_N at each"
                    + " θ. Indeed the maximum of the two absolute projections of any two"
                    + " distinct difference directions has a positive minimum over θ, and only"
                    + " finitely many such pairs occur.")),
                Paragraph(Text(
                    "Let a and b be the sums of the first and last N packets, each scaled"
                    + " by N⁻¹ᐟ². Each rotated packet has the vacuum Gaussian modulus centered"
                    + " at R ℓ_θ(wᵢ). Truncate each at radius Rδ_N/3, choosing R large enough"
                    + " that the removed norm per packet is ≤1/N. At most one pair of"
                    + " truncated supports overlaps at any angle. The L² norm of the pointwise"
                    + " minimum of the truncated sums is at most N⁻¹ᐟ². The two tails add at"
                    + " most 2N⁻¹ᐟ² uniformly. The off-diagonal Gaussian packet overlaps can"
                    + " all be made ≤N⁻³ by the same choice of large R. Normalization and"
                    + " Gram–Schmidt then perturb the two sums by O(N⁻²), so the orthonormal"
                    + " sign pair gives modulus discrepancy O(N⁻¹ᐟ²) uniformly over all θ. The"
                    + " phase distance stays √2.")),
                Paragraph(Text(
                    "The continuous-angle conclusion also follows from the"
                    + " vacuum/high-index Hermite sign pair, using the Filippov–Man’ko"
                    + " tomogram and local Hermite amplitude estimates. For normalized"
                    + " wavefunctions the modulus discrepancy is √2 times their outcome"
                    + " Hellinger distance. The finite-group result and its operator-algebra"
                    + " examples constrain the source's three- and four-setting problem, whose"
                    + " arbitrary-unitary case remains open.")))),
            new DocumentBlock.Section(H("Three stable settings for real pure states"), Blocks(
                Paragraph(Text(
                    "On nonzero separable atomless L², restrict the pure states to wavefunctions "
                    + "that are real after a global phase. Three complex-linear unitaries that "
                    + "commute with conjugation suffice for uniform modulus stability on this "
                    + "class. The phase distance is at most 2³³ times the largest of the three "
                    + "L² modulus discrepancies. One setting can be the identity.")),
                Paragraph(Text(
                    "Three independent Haar orthogonal bases give a finite-dimensional estimate "
                    + "by a sphere-cap bound over all sign choices and a net over pairs. Uniform "
                    + "fourth moments of the lattice expressions pass the estimate to a whole "
                    + "atomless L² space. Including the inverse operators in those expressions "
                    + "makes the limiting settings surjective. Two conjugation-preserving "
                    + "settings admit real orthogonal sign pairs with arbitrarily close data, "
                    + "so three is optimal within that operator class.")),
                Paragraph(Text(
                    "In the constructed triple, no pair of settings jointly localizes. A "
                    + "jointly localizing complex sequence could be made real by choosing its "
                    + "larger real or imaginary part, giving a real near-collision with the "
                    + "remaining singleton setting. Conjugate complex inputs from two "
                    + "orthogonal real vectors still give exact equal data for this triple. "
                    + "The existence of uniformly stable arbitrary complex triples and "
                    + "quadruples remains open. The proof is in request #1247.")))))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
