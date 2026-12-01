using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class RelativeConeFacetAttachmentDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeFacetAttachment";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Facet attachments of relative cone covers",
        H("Facet attachments of relative cone covers"),
        Blocks(Describe.Lean(
            DescribeId.Create("relative-cone-facet-attachment-compressed-contraction"),
            DeclarationHandle.Create($"{Module}.compressed_contracts_of_attachment"),
            H("Compressed face contractions extend across facet attachments"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "The complexes share a facet of rank at least four. Assume the child-only vertices precede every parent vertex, the child has the specified fold data, and the compressed parent contracts in the parent. "
                + "The child fold fixes the interface vertices. Changing one source vertex at a time bounds every parent comparison by one less than the facet rank, so it survives puncturing."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("relative-cone-facet-attachment-category-two"),
            DeclarationHandle.Create($"{Module}.stable_category_two_of_attachment"),
            H("The attached base gives stable category two"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "Under the attachment hypotheses, take a fresh apex and an endpoint that is a parent vertex. "
                + "If the attached base is pure of the given rank and each ridge belongs to a second facet, the contraction gives a categorical two-cover at an ordinary depth. "
                + "Purity and the second facet at each ridge give the lower bound at every depth, so the stable category is two."))),
            DescribeRole.Theorem))));
}
