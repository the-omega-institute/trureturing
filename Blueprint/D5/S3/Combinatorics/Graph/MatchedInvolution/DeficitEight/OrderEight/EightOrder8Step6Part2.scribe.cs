using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight;

internal sealed class EightOrder8Step6Part2Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Step6Part2.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked edge insertion and relabeling cover the next class representatives at the indicated order.",
        H("Eight order8step6part2"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8step6part2-part6-32"),
                DeclarationHandle.Create(Prefix + "part6_32"),
                H("Part6 32"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 8, each new edge inserted into a preceding representative in the batch beginning at offset 32 at edge count 6 admits a checked permutation to a representative at edge count 7."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8step6part2-part6-36"),
                DeclarationHandle.Create(Prefix + "part6_36"),
                H("Part6 36"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 8, each new edge inserted into a preceding representative in the batch beginning at offset 36 at edge count 6 admits a checked permutation to a representative at edge count 7."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8step6part2-part6-40"),
                DeclarationHandle.Create(Prefix + "part6_40"),
                H("Part6 40"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 8, each new edge inserted into a preceding representative in the batch beginning at offset 40 at edge count 6 admits a checked permutation to a representative at edge count 7."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8step6part2-part6-44"),
                DeclarationHandle.Create(Prefix + "part6_44"),
                H("Part6 44"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 8, each new edge inserted into a preceding representative in the batch beginning at offset 44 at edge count 6 admits a checked permutation to a representative at edge count 7."))), DescribeRole.Theorem)),
        []));
}
