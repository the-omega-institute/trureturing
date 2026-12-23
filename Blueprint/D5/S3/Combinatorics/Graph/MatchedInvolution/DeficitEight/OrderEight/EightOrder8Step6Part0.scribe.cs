using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight;

internal sealed class EightOrder8Step6Part0Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Step6Part0.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked edge insertion and relabeling cover the next class representatives at the indicated order.",
        H("Eight order8step6part0"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8step6part0-part6-0"),
                DeclarationHandle.Create(Prefix + "part6_0"),
                H("Part6 0"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 8, each new edge inserted into a preceding representative in the batch beginning at offset 0 at edge count 6 admits a checked permutation to a representative at edge count 7."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8step6part0-part6-4"),
                DeclarationHandle.Create(Prefix + "part6_4"),
                H("Part6 4"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 8, each new edge inserted into a preceding representative in the batch beginning at offset 4 at edge count 6 admits a checked permutation to a representative at edge count 7."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8step6part0-part6-8"),
                DeclarationHandle.Create(Prefix + "part6_8"),
                H("Part6 8"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 8, each new edge inserted into a preceding representative in the batch beginning at offset 8 at edge count 6 admits a checked permutation to a representative at edge count 7."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8step6part0-part6-12"),
                DeclarationHandle.Create(Prefix + "part6_12"),
                H("Part6 12"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 8, each new edge inserted into a preceding representative in the batch beginning at offset 12 at edge count 6 admits a checked permutation to a representative at edge count 7."))), DescribeRole.Theorem)),
        []));
}
