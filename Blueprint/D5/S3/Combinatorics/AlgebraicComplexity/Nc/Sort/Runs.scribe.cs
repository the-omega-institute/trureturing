using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Sort;

internal sealed class RunsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Programs given by their structured runs", H("Programs given by their structured runs"),
        Blocks(
            Paragraph(Text("A series on channels is described by a family of runs: every run emits words on the channels and has a weight. The sum of the series over all words with given projections is the sum of the weights of the runs that emit these projections.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Sort/Runs.pi"),
                H("pi"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("A sequence of choices.")))))));
}
