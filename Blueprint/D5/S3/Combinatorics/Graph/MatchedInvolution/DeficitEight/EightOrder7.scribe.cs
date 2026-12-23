using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight;

internal sealed class EightOrder7Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightOrder7.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked edge insertion and relabeling cover the next class representatives at the indicated order.",
        H("Eight order7"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder7-steps"),
                DeclarationHandle.Create(Prefix + "steps"),
                H("Steps"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 7, every representative and every absent edge at edge count j below 8 have a relabelled representative at edge count j plus one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder7-selected6-covers"),
                DeclarationHandle.Create(Prefix + "selected6_covers"),
                H("Selected6 coverage"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every graph of this order, the selected list represents precisely the eligible isomorphism classes represented by the terminal level, by composition of the batch coverage proofs."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder7-selected8-covers"),
                DeclarationHandle.Create(Prefix + "selected8_covers"),
                H("Selected8 coverage"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every graph of this order, the selected list represents precisely the eligible isomorphism classes represented by the terminal level, by composition of the batch coverage proofs."))), DescribeRole.Theorem)),
        []));
}
