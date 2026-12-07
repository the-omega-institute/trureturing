using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.WachsWeakOrder;

internal sealed class WachsJoinDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Combinatorics/Permutation/WachsWeakOrder/Join.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/brentisentinelli2022wachs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Joins in the induced Wachs order", H("Joins in the induced Wachs order"),
        Blocks(
            Describe.Lean(DescribeId.Create("wachs-join-exists-leftweak-join-at-record"),
                DeclarationHandle.Create(Root + "exists_leftWeak_join_at_record"), H("Constructing the least Wachs upper bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Expand the block ranking to a permutation in which the singleton is at the last common odd record. Reverse a two-position block exactly when either input inverts its two positions. The inversions of this permutation contain both inputs and are forced in every Wachs common upper bound."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wachs-join-exists-leftweak-join"),
                DeclarationHandle.Create(Root + "exists_leftWeak_join"), H("Every pair has a join"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Take the last common odd record of the inputs and use the construction at that record."))), DescribeRole.Theorem))));
}
