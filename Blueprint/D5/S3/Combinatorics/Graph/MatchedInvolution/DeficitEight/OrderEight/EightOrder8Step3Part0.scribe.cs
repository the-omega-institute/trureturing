using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight;

internal sealed class EightOrder8Step3Part0Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Step3Part0.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked edge insertion and relabeling cover the next class representatives at the indicated order.",
        H("Eight order8step3part0"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8step3part0-part3-0"),
                DeclarationHandle.Create(Prefix + "part3_0"),
                H("Part3 0"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 8, each new edge inserted into a preceding representative in the batch beginning at offset 0 at edge count 3 admits a checked permutation to a representative at edge count 4."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8step3part0-part3-4"),
                DeclarationHandle.Create(Prefix + "part3_4"),
                H("Part3 4"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 8, each new edge inserted into a preceding representative in the batch beginning at offset 4 at edge count 3 admits a checked permutation to a representative at edge count 4."))), DescribeRole.Theorem)),
        []));
}
