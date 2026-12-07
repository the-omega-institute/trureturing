using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight;

internal sealed class EightOrder8Step7Part5Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Step7Part5.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked edge insertion and relabeling cover the next class representatives at the indicated order.",
        H("Eight order8step7part5"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8step7part5-part7-80"),
                DeclarationHandle.Create(Prefix + "part7_80"),
                H("Part7 80"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 8, each new edge inserted into a preceding representative in the batch beginning at offset 80 at edge count 7 admits a checked permutation to a representative at edge count 8."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8step7part5-part7-84"),
                DeclarationHandle.Create(Prefix + "part7_84"),
                H("Part7 84"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 8, each new edge inserted into a preceding representative in the batch beginning at offset 84 at edge count 7 admits a checked permutation to a representative at edge count 8."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8step7part5-part7-88"),
                DeclarationHandle.Create(Prefix + "part7_88"),
                H("Part7 88"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 8, each new edge inserted into a preceding representative in the batch beginning at offset 88 at edge count 7 admits a checked permutation to a representative at edge count 8."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8step7part5-part7-92"),
                DeclarationHandle.Create(Prefix + "part7_92"),
                H("Part7 92"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 8, each new edge inserted into a preceding representative in the batch beginning at offset 92 at edge count 7 admits a checked permutation to a representative at edge count 8."))), DescribeRole.Theorem)),
        []));
}
