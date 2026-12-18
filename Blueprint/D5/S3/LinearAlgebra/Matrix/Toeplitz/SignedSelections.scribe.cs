using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix.Toeplitz;

internal sealed class SignedSelectionsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signed reciprocal selections.",
        H("Signed reciprocal selections"),
        Blocks(Describe.Lean(
            DescribeId.Create("sum-multiplicities"),
            DeclarationHandle.Create("D5/S3/LinearAlgebra/Matrix/Toeplitz/SignedSelections.sum_multiplicities"),
            H("Signed reciprocal selections"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LinearAlgebra/alekseyevkhomovsky2026structuredrecurrences")),
            Blocks(Paragraph(Text("Each reciprocal pair is unselected or contributes a single lower or upper root to the signed label. Selecting both roots changes the coefficient sum but preserves the base. The degree calculation compares the permitted sizes of full selections, and the total multiplicity sums one plus the maximal degree over all signed labels."))),
            DescribeRole.Theorem))));
}
