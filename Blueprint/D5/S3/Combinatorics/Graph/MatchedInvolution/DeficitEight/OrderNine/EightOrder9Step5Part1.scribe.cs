using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine;

internal sealed class EightOrder9Step5Part1Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/EightOrder9Step5Part1.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked edge insertion and relabeling cover the next class representatives at the indicated order.",
        H("Eight order9step5part1"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder9step5part1-part5-16"),
                DeclarationHandle.Create(Prefix + "part5_16"),
                H("Part5 16"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 9, each new edge inserted into a preceding representative in the batch beginning at offset 16 at edge count 5 admits a checked permutation to a representative at edge count 6."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder9step5part1-part5-20"),
                DeclarationHandle.Create(Prefix + "part5_20"),
                H("Part5 20"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 9, each new edge inserted into a preceding representative in the batch beginning at offset 20 at edge count 5 admits a checked permutation to a representative at edge count 6."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder9step5part1-part5-24"),
                DeclarationHandle.Create(Prefix + "part5_24"),
                H("Part5 24"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 9, each new edge inserted into a preceding representative in the batch beginning at offset 24 at edge count 5 admits a checked permutation to a representative at edge count 6."))), DescribeRole.Theorem)),
        []));
}
