using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix.Toeplitz;

internal sealed class LaurentFinitePartDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact degree of a signed Laurent mode.",
        H("Exact degree of a signed Laurent mode"),
        Blocks(Describe.Lean(
            DescribeId.Create("signedmode-laurent-degree"),
            DeclarationHandle.Create("D5/S3/LinearAlgebra/Matrix/Toeplitz/LaurentFinitePart.signedMode_laurent_degree"),
            H("Exact degree of a signed Laurent mode"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LinearAlgebra/alekseyevkhomovsky2026structuredrecurrences")),
            Blocks(Paragraph(Text("The finite part of a Laurent-weighted formal exponential is a polynomial in the size index. At the maximal degree, the leading terms of the permitted selections have the same sign after reciprocal pairing. Their weighted sum has a nonzero top coefficient."))),
            DescribeRole.Theorem))));
}
