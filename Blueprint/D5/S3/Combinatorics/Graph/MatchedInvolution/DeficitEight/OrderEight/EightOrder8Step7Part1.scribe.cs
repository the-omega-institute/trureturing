using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight;

internal sealed class EightOrder8Step7Part1Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Step7Part1.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked edge insertion and relabeling cover the next class representatives at the indicated order.",
        H("Eight order8step7part1"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8step7part1-part7-16"),
                DeclarationHandle.Create(Prefix + "part7_16"),
                H("Part7 16"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 8, each new edge inserted into a preceding representative in the batch beginning at offset 16 at edge count 7 admits a checked permutation to a representative at edge count 8."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8step7part1-part7-20"),
                DeclarationHandle.Create(Prefix + "part7_20"),
                H("Part7 20"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 8, each new edge inserted into a preceding representative in the batch beginning at offset 20 at edge count 7 admits a checked permutation to a representative at edge count 8."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8step7part1-part7-24"),
                DeclarationHandle.Create(Prefix + "part7_24"),
                H("Part7 24"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 8, each new edge inserted into a preceding representative in the batch beginning at offset 24 at edge count 7 admits a checked permutation to a representative at edge count 8."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8step7part1-part7-28"),
                DeclarationHandle.Create(Prefix + "part7_28"),
                H("Part7 28"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 8, each new edge inserted into a preceding representative in the batch beginning at offset 28 at edge count 7 admits a checked permutation to a representative at edge count 8."))), DescribeRole.Theorem)),
        []));
}
