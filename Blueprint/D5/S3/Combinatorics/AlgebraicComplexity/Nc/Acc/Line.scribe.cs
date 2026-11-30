using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Acc;

internal sealed class LineDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A polynomial along a line", H("A polynomial along a line"),
        Blocks(
            Paragraph(Text("The parts of positive degree of the gates of a circuit, along a line, are power series that satisfy quadratic equations; `W` sums the coefficients of products of them.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Acc/Line.coeff_mul_succ"),
                H("coeff_mul_succ"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The inner part of a product.")))))));
}
