using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine;

internal sealed class EightOrder9Step7Part8Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/EightOrder9Step7Part8.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked edge insertion and relabeling cover the next class representatives at the indicated order.",
        H("Eight order9step7part8"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder9step7part8-part7-128"),
                DeclarationHandle.Create(Prefix + "part7_128"),
                H("Part7 128"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 9, each new edge inserted into a preceding representative in the batch beginning at offset 128 at edge count 7 admits a checked permutation to a representative at edge count 8."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder9step7part8-part7-132"),
                DeclarationHandle.Create(Prefix + "part7_132"),
                H("Part7 132"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 9, each new edge inserted into a preceding representative in the batch beginning at offset 132 at edge count 7 admits a checked permutation to a representative at edge count 8."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder9step7part8-part7-136"),
                DeclarationHandle.Create(Prefix + "part7_136"),
                H("Part7 136"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 9, each new edge inserted into a preceding representative in the batch beginning at offset 136 at edge count 7 admits a checked permutation to a representative at edge count 8."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder9step7part8-part7-140"),
                DeclarationHandle.Create(Prefix + "part7_140"),
                H("Part7 140"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 9, each new edge inserted into a preceding representative in the batch beginning at offset 140 at edge count 7 admits a checked permutation to a representative at edge count 8."))), DescribeRole.Theorem)),
        []));
}
