using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine;

internal sealed class EightOrder9Step7Part7Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/EightOrder9Step7Part7.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked edge insertion and relabeling cover the next class representatives at the indicated order.",
        H("Eight order9step7part7"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder9step7part7-part7-112"),
                DeclarationHandle.Create(Prefix + "part7_112"),
                H("Part7 112"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 9, each new edge inserted into a preceding representative in the batch beginning at offset 112 at edge count 7 admits a checked permutation to a representative at edge count 8."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder9step7part7-part7-116"),
                DeclarationHandle.Create(Prefix + "part7_116"),
                H("Part7 116"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 9, each new edge inserted into a preceding representative in the batch beginning at offset 116 at edge count 7 admits a checked permutation to a representative at edge count 8."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder9step7part7-part7-120"),
                DeclarationHandle.Create(Prefix + "part7_120"),
                H("Part7 120"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 9, each new edge inserted into a preceding representative in the batch beginning at offset 120 at edge count 7 admits a checked permutation to a representative at edge count 8."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder9step7part7-part7-124"),
                DeclarationHandle.Create(Prefix + "part7_124"),
                H("Part7 124"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 9, each new edge inserted into a preceding representative in the batch beginning at offset 124 at edge count 7 admits a checked permutation to a representative at edge count 8."))), DescribeRole.Theorem)),
        []));
}
