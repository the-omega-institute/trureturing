using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Cut;

internal sealed class PlayDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One move of the play", H("One move of the play"),
        Blocks(
            Paragraph(Text("Parties hold copies of units. A unit has two holders. The value of a position is the sum over all contents of the copies (units that have not been seen are empty) of a joint weight, restricted to contents in which the two copies of every current unit agree. A move takes some current units of two crossing bundles away and replaces the condition that their copies agree by tables at the four parties and new units, summed over the outcomes.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cut/Play.sum_contents_union"),
                H("sum_contents_union"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Contents for `Seen ∪ New` whose copies of the new units agree = old contents and common contents.")))))));
}
