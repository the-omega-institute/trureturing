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
                "The inner product of two packet vectors is their Gaussian overlap.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
