using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Wigner;

internal sealed class PacketMassDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/Wigner/PacketMass.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumStates/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Interference between ternary-separated Gaussian packets gives unbounded Wigner mass.",
        H("PacketMass"),
        Blocks(
            Entry("packetsum", "packetSum", "Packet Sum",
                "The finite sum of real Gaussian packets multiplied by a real normalization factor and embedded into complex wavefunctions.", DescribeRole.Definition),
            Entry("packetsumvector", "packetSumVector", "Packet Sum Vector",
                "The finite scaled packet sum interpreted as an L² vector.", DescribeRole.Definition),
            Entry("packetsumvector-ae", "packetSumVector_ae", "Packet Sum Vector ae",
                "The L² vector agrees almost everywhere with the pointwise packet sum.", DescribeRole.Theorem),
            Entry("packet-wigner-integral", "packet_wigner_integral", "Packet wigner integral",
                "The signed real Wigner integral equals the squared L² norm of the packet vector.", DescribeRole.Theorem),
            Entry("packet-wigner-square-integral", "packet_wigner_square_integral", "Packet wigner square integral",
                "The squared real Wigner integral equals the fourth power of the vector norm divided by 2 pi.", DescribeRole.Theorem),
            Entry("packet-wigner-schwartz", "packet_wigner_schwartz", "Packet wigner schwartz",
                "The real Wigner transform of the finite packet sum is Schwartz.", DescribeRole.Theorem),
            Entry("packet-wigner-mass-unbounded", "packet_wigner_mass_unbounded", "Packet wigner mass unbounded",
                "For every real target, a finite normalized packet sum has absolute Wigner mass strictly above the target. Distinct ternary pair midpoints separate the interference terms.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
