using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.FiniteCopyReadout;

internal sealed class FiniteCopyPhysicalLowerDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/FiniteCopyReadout/PhysicalLower.";
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/HilbertOperators/auriclexa2026finitecopyreadout");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The child bound for the canonical success branch",
        H("The child bound for the canonical success branch"),
        Blocks(
            Result("physical-child-lower-bound", "finite_copy_child_lower_bound", "A canonical CP success branch obeys the finite-probe rank bound", "The finite Kraus representation produces the same output on every probe. Positive success permits normalization, so the block-weight identities apply to the actual readout."))));

    private static DocumentBlock Result(string id, string declaration, string title, string content) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Manuscript),
            Blocks(Paragraph(Text(content))),
            DescribeRole.Theorem);
}
