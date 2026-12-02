using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Wigner;

internal sealed class PacketPureStateDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/Wigner/PacketPureState.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rank-one realization and trace of a pure position kernel.",
        H("PacketPureState"),
        Blocks(
            Entry("rankone-trace", "rankOne_trace", "Rank One trace",
                "The trace of a rank-one operator from a vector to itself is its squared norm.", DescribeRole.Theorem),
            Entry("memlp-purekernel", "memLp_pureKernel", "Mem Lp pure Kernel",
                "An L² wavefunction defines a square-integrable pure position kernel.", DescribeRole.Theorem),
            Entry("rankone-positionkernel", "rankOne_positionKernel", "Rank One position Kernel",
                "The integral operator with the pure position kernel of an L² vector agrees with its rank-one operator.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
