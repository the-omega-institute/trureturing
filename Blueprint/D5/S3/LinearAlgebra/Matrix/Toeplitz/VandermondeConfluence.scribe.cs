using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix.Toeplitz;

internal sealed class VandermondeConfluenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The first term of a confluent determinant.",
        H("The first term of a confluent determinant"),
        Blocks(Describe.Lean(
            DescribeId.Create("leading-weighted-moment"),
            DeclarationHandle.Create("D5/S3/LinearAlgebra/Matrix/Toeplitz/VandermondeConfluence.leading_weighted_moment"),
            H("The first term of a confluent determinant"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LinearAlgebra/alekseyevkhomovsky2026structuredrecurrences")),
            Blocks(Paragraph(Text("A Vandermonde determinant with one block of exponential rows and one block of monomial rows gives the first nonzero weighted moment of the subset sums. Its coefficient is the determinant of reciprocal factorial entries."))),
            DescribeRole.Theorem))));
}
