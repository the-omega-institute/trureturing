using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix.Toeplitz;

internal sealed class DistantRootsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Real roots of the distant pencil.",
        H("Real roots of the distant pencil"),
        Blocks(Describe.Lean(
            DescribeId.Create("distantfactor-small-pos-roots"),
            DeclarationHandle.Create("D5/S3/LinearAlgebra/Matrix/Toeplitz/DistantRoots.distantFactor_small_pos_roots"),
            H("Real roots of the distant pencil"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LinearAlgebra/alekseyevkhomovsky2026structuredrecurrences")),
            Blocks(Paragraph(Text("The logistic change of coordinate places the roots of the initial polynomial in the compact interval. For the pencil of even degree and sufficiently small positive parameter, it then gives the full list of distinct negative roots. The zero fiber has one fewer finite root and each finite zero is simple."))),
            DescribeRole.Theorem))));
}
