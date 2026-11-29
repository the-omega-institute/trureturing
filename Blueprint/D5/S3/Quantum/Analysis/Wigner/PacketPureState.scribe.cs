using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Wigner;

internal sealed class PacketPureStateDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/Wigner/PacketPureState.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumStates/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Unbounded absolute Wigner mass for positive trace-one one-mode pure states.",
        H("PacketPureState"),
        Blocks(
            Entry("rankone-trace", "rankOne_trace", "Rank One trace",
                "The trace of a rank-one operator from a vector to itself is its squared norm.", DescribeRole.Theorem),
            Entry("memlp-purekernel", "memLp_pureKernel", "Mem Lp pure Kernel",
                "An L² wavefunction defines a square-integrable pure position kernel.", DescribeRole.Theorem),
            Entry("rankone-positionkernel", "rankOne_positionKernel", "Rank One position Kernel",
                "The integral operator with the pure position kernel of an L² vector agrees with its rank-one operator.", DescribeRole.Theorem),
            Entry("pure-state-wigner-mass-unbounded", "pure_state_wigner_mass_unbounded", "Pure state wigner mass unbounded",
                "For every real target, a positive trace-one rank-one projection has a real Schwartz Wigner function of absolute mass greater than the target, with signed integral one and squared integral 1/(2 pi).", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
