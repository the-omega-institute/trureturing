using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.FiniteCopyReadout;

internal sealed class FiniteCopyAbstractLowerDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/FiniteCopyReadout/AbstractLower.";
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/HilbertOperators/auriclexa2026finitecopyreadout");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The child-dimension bound from a finite probe set",
        H("The child-dimension bound from a finite probe set"),
        Blocks(
            Result("root-of-unity-interpolation", "gram_entries_equal_on_circle", "The specified roots determine each Gram entry", "Multiplication by the phase to the copy count makes the Gram difference a polynomial of degree at most twice the copy count."),
            Result("circle-rank-test", "lower_bound_from_phase_and_basis", "The phase probes and basis blocks bound the child dimension", "Equal Gram matrices bound the evaluated Kraus rank on the circle. A square compression of selected independent rows at zero gives a polynomial determinant that preserves the rank bound at the basis input."))));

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
