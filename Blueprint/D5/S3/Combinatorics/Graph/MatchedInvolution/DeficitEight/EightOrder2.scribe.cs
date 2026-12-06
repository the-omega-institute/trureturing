using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight;

internal sealed class EightOrder2Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightOrder2.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked edge insertion and relabeling cover the next class representatives at the indicated order.",
        H("Eight order2"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder2-steps"),
                DeclarationHandle.Create(Prefix + "steps"),
                H("Steps"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At vertex order 2, every representative and every absent edge at edge count j below 1 have a relabelled representative at edge count j plus one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder2-selected1-eq"),
                DeclarationHandle.Create(Prefix + "selected1_eq"),
                H("Selected1 eq"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Filtering the representatives at edge count 1 by the deficit-eight usable-type predicate yields exactly the listed selected representatives."))), DescribeRole.Theorem)),
        []));
}
