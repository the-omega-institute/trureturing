using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.WachsWeakOrder;

internal sealed class WachsOddRecordDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Combinatorics/Permutation/WachsWeakOrder/OddRecord.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/brentisentinelli2022wachs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The last common odd record", H("The last common odd record"),
        Blocks(
            Describe.Lean(DescribeId.Create("wachs-oddrecord-exists-last-common-odd-record"),
                DeclarationHandle.Create(Root + "exists_last_common_odd_record"), H("A last common odd record exists"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The first position is a record of both permutations. The finite set of their common odd record positions has a maximum."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wachs-oddrecord-last-common-odd-record-forces"),
                DeclarationHandle.Create(Root + "last_common_odd_record_forces"), H("Constraints on every common upper bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The singleton of a Wachs common upper bound lies at or before the record. Every position strictly after the record is inverted with it."))), DescribeRole.Theorem))));
}
