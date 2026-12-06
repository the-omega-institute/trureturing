using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight;

internal sealed class DeficitEightSupportDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/DeficitEightSupport.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An admissible order below sixteen misses a support class attained at sixteen.",
        H("Deficit eight support"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-deficiteightsupport-deficiteight-lt-plateau"),
                DeclarationHandle.Create(Prefix + "deficitEight_lt_plateau"),
                H("Deficit eight lt plateau"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For an admissible order n below sixteen, the deficit-eight count is strictly less than the deficit-eight count at order sixteen."))), DescribeRole.Theorem)),
        []));
}
