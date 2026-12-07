using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine;

internal sealed class EightOrder9Step6Part3Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/EightOrder9Step6Part3.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked edge insertion and relabeling cover the next class representatives at the indicated order.",
        H("Eight order9step6part3"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder9step6part3-part6-48"),
                DeclarationHandle.Create(Prefix + "part6_48"),
                H("Part6 48"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 9, each new edge inserted into a preceding representative in the batch beginning at offset 48 at edge count 6 admits a checked permutation to a representative at edge count 7."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder9step6part3-part6-52"),
                DeclarationHandle.Create(Prefix + "part6_52"),
                H("Part6 52"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 9, each new edge inserted into a preceding representative in the batch beginning at offset 52 at edge count 6 admits a checked permutation to a representative at edge count 7."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder9step6part3-part6-56"),
                DeclarationHandle.Create(Prefix + "part6_56"),
                H("Part6 56"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 9, each new edge inserted into a preceding representative in the batch beginning at offset 56 at edge count 6 admits a checked permutation to a representative at edge count 7."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder9step6part3-part6-60"),
                DeclarationHandle.Create(Prefix + "part6_60"),
                H("Part6 60"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 9, each new edge inserted into a preceding representative in the batch beginning at offset 60 at edge count 6 admits a checked permutation to a representative at edge count 7."))), DescribeRole.Theorem)),
        []));
}
