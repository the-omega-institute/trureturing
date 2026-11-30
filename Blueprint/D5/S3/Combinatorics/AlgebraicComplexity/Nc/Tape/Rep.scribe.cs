using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Tape;

internal sealed class RepDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Linear representations of series on words", H("Linear representations of series on words"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Tape/Rep.star_series"),
                H("star_series"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("A series is a function `List Ω → F`. A linear representation of dimension `n` gives the value of the series at a word as (row vector) · (product of matrices, one for each letter) · (column vector). Sums, products and stars (over non-empty factors) of represented series are represented, and dimensions add up.")))))));
}
