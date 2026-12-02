using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.DoubleOccurrence;

internal sealed class PairBoundDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/DoubleOccurrence/PairBound.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A word of recurrence index two has at most four maximal mate pairs.",
        H("The Four-Pair Bound"),
        Blocks(
            Describe.Lean(DescribeId.Create("at-most-four-maximal-pairs"),
                DeclarationHandle.Create(Prefix + "indexTwo_pairClasses_le_four"), H("At most four maximal pairs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Deleting the two blocks creates at most two new positional adjacencies. A newly joined pair of mate edges uses at least one such adjacency. Joining the surviving classes into one therefore leaves at most three old classes."))), DescribeRole.Theorem))));
}
