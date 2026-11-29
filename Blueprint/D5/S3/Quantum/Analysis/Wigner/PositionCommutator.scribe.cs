using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Wigner;

internal sealed class PositionCommutatorDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/Wigner/PositionCommutator.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumStates/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weak position commutators and the momentum derivative of the Wigner transform.",
        H("PositionCommutator"),
        Blocks(
            Entry("positionmul", "positionMul", "Position Mul",
                "Multiplication by x of a complex L² vector on the full first domain, where x times the vector belongs to L².", DescribeRole.Definition),
            Entry("position-commutator-kernel", "position_commutator_kernel", "Position commutator kernel",
                "When the kernel and its relative-coordinate product are in L², the operator with kernel (x-y)K(x,y) realizes the weak commutator on the full first position domain.", DescribeRole.Theorem),
            Entry("wigner-position-derivative", "wigner_position_derivative", "Wigner position derivative",
                "The Wigner transform of the position commutator kernel (x-y)K(x,y) equals i times the momentum derivative of the Wigner transform of K, with the stated Schwartz section hypothesis.", DescribeRole.Theorem),
            Entry("position-commutator-trace-sq", "position_commutator_trace_sq", "Position commutator trace sq",
                "Under the stated kernel and section assumptions, the Hilbert–Schmidt square of the position commutator is 2 pi times the corresponding Wigner derivative square integral.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
