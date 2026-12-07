using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight;

internal sealed class EightOrder8Step1Part0Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Step1Part0.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked edge insertion and relabeling cover the next class representatives at the indicated order.",
        H("Eight order8step1part0"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8step1part0-part1-0"),
                DeclarationHandle.Create(Prefix + "part1_0"),
                H("Part1 0"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 8, each new edge inserted into a preceding representative in the batch beginning at offset 0 at edge count 1 admits a checked permutation to a representative at edge count 2."))), DescribeRole.Theorem)),
        []));
}
