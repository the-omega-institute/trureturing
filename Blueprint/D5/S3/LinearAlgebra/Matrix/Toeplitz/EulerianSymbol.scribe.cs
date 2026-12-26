using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix.Toeplitz;

internal sealed class EulerianSymbolDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The damped Eulerian symbol.",
        H("The damped Eulerian symbol"),
        Blocks(Describe.Lean(
            DescribeId.Create("rationaltoeplitz-eq-dampedmatrix"),
            DeclarationHandle.Create("D5/S3/LinearAlgebra/Matrix/Toeplitz/EulerianSymbol.rationalToeplitz_eq_dampedMatrix"),
            H("The damped Eulerian symbol"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LinearAlgebra/alekseyevkhomovsky2026structuredrecurrences")),
            Blocks(Paragraph(Text("The Eulerian power-generating series identifies each rational-symbol coefficient. In position (i,j), a nonzero signed distance contributes the corresponding power of its absolute value times the same power of the damping parameter. The zero distance gives the separate diagonal parameter."))),
            DescribeRole.Theorem))));
}
