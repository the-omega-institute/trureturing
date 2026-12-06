using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight;

internal sealed class EightOrder3Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightOrder3.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked edge insertion and relabeling cover the next class representatives at the indicated order.",
        H("Eight order3"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder3-steps"),
                DeclarationHandle.Create(Prefix + "steps"),
                H("Steps"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 3, every representative and every absent edge at edge count j below 3 have a relabelled representative at edge count j plus one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder3-selected2-eq"),
                DeclarationHandle.Create(Prefix + "selected2_eq"),
                H("Selected2 eq"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Filtering the representatives at edge count 2 by the deficit-eight usable-type predicate yields exactly the listed selected representatives."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder3-selected3-eq"),
                DeclarationHandle.Create(Prefix + "selected3_eq"),
                H("Selected3 eq"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Filtering the representatives at edge count 3 by the deficit-eight usable-type predicate yields exactly the listed selected representatives."))), DescribeRole.Theorem)),
        []));
}
