using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions;
internal sealed class LiCompositionDonorTransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "LiCompositionDonorTransfer", H("Marked donor transfer for fixed-length composition maxima"), Blocks(
            Describe.Lean(DescribeId.Create("actual-marked-donor-bound"), DeclarationHandle.Create("D5/S3/Combinatorics/Partitions/LiCompositionDonorTransfer.actual_marked_donor_bound"),
                H("Exact lower-tail donor bound on actual positive compositions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Start with a capped ordered positive composition of length n+1, a marked part attaining the cap, and an eligible distinct donor whose part is at least two. Move one unit from the donor to the marked part. The resulting actual Composition has unique maximum bound+1; the output together with the donor's complement index recovers the input and marks. The count of marked inputs is therefore at most n times the protected Li maximum count at bound+1. This is the finite lower-tail counting mechanism behind the written eventual-unimodality theorem for fixed mean ratio, not a native asymptotic claim or a proof of all finite rows."))), DescribeRole.Theorem))));
}
