using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.PureState;

internal sealed class CubeAntipodeFidelityUniquenessDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/PureState/CubeAntipodeFidelityUniqueness.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026cubefidelity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniqueness on five-copy symmetric inputs",
        H("Uniqueness on five-copy symmetric inputs"),
        Blocks(
            Result("cube-symmetric-channel-uniqueness", "full_cube_channel_unique", "A unique action on the symmetric input space",
                "Compress the Kraus operators of any completely positive trace-preserving channel to the normalized Dicke basis. The eight promise equations and trace preservation make its action agree with the seven-row construction on every matrix in that basis."))));

    private static DocumentBlock Result(string id, string declaration, string title, string explanation) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(explanation))),
            DescribeRole.Theorem);
}
