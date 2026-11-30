using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc;

internal sealed class WidePermDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Grid sums and sums of products of wide clauses as projections", H("Grid sums and sums of products of wide clauses as projections"),
        Blocks(
            Paragraph(Text("A wide clause is a weight that applies when all literals of a list hold. A sum over bits of a product of wide clauses is a grid sum, so it is a projection of every family that is complete for grid sums. Grid sums are permanents if 2 ≠ 0.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/WidePerm.mlExtC"),
                H("mlExtC"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The extension with weights `X i` (bit 1) and `1 - c * X i` (bit 0)."))), DescribeRole.Definition))));
}
