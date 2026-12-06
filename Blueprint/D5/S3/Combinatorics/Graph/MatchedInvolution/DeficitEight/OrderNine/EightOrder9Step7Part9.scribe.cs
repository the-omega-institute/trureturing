using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine;

internal sealed class EightOrder9Step7Part9Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/EightOrder9Step7Part9.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked edge insertion and relabeling cover the next class representatives at the indicated order.",
        H("Eight order9step7part9"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder9step7part9-part7-144"),
                DeclarationHandle.Create(Prefix + "part7_144"),
                H("Part7 144"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 9, each new edge inserted into a preceding representative in the batch beginning at offset 144 at edge count 7 admits a checked permutation to a representative at edge count 8."))), DescribeRole.Theorem)),
        []));
}
