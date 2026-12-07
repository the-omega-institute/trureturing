using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight;

internal sealed class EightOrder4Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightOrder4.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked edge insertion and relabeling cover the next class representatives at the indicated order.",
        H("Eight order4"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder4-steps"),
                DeclarationHandle.Create(Prefix + "steps"),
                H("Steps"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 4, every representative and every absent edge at edge count j below 6 have a relabelled representative at edge count j plus one."))), DescribeRole.Theorem)),
        []));
}
