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
            Describe.Lean(DescribeId.Create("matched-involution-eightorder7-selected6-eq"),
                DeclarationHandle.Create(Prefix + "selected6_eq"),
                H("Selected6 eq"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Filtering the representatives at edge count 6 by the deficit-eight usable-type predicate yields exactly the listed selected representatives."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder7-selected8-eq"),
                DeclarationHandle.Create(Prefix + "selected8_eq"),
                H("Selected8 eq"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Filtering the representatives at edge count 8 by the deficit-eight usable-type predicate yields exactly the listed selected representatives."))), DescribeRole.Theorem)),
        []));
}
