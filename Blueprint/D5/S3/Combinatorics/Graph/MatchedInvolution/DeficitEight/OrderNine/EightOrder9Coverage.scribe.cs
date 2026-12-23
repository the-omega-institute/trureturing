using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine;

internal sealed class EightOrder9CoverageDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/EightOrder9Coverage.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked edge insertion and relabeling cover the next class representatives at the indicated order.",
        H("Eight order9coverage"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder9coverage-coveragesteps"),
                DeclarationHandle.Create(Prefix + "coverageSteps"),
                H("Coverage steps"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 9, every representative and every absent edge at edge count j below 8 have a relabelled representative at edge count j plus one."))), DescribeRole.Theorem)),
        []));
}
