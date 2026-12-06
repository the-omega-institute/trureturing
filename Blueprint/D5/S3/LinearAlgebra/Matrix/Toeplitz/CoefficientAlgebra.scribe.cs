using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix.Toeplitz;

internal sealed class CoefficientAlgebraDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coefficient spaces for rational Toeplitz symbols.",
        H("Coefficient spaces for rational Toeplitz symbols"),
        Blocks(Describe.Lean(
            DescribeId.Create("det-toeplitzcolumns"),
            DeclarationHandle.Create("D5/S3/LinearAlgebra/Matrix/Toeplitz/CoefficientAlgebra.det_toeplitzColumns"),
            H("Coefficient spaces for rational Toeplitz symbols"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LinearAlgebra/alekseyevkhomovsky2026structuredrecurrences")),
            Blocks(Paragraph(Text("Polynomial division, the coefficient form of the Vandermonde determinant, and the order of the row and column blocks map the finite Toeplitz determinant to one in polynomial coefficient space."))),
            DescribeRole.Theorem))));
}
