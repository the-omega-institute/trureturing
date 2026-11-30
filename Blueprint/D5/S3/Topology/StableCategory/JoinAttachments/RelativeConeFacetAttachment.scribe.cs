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
                "Place the new child vertices before every parent vertex. "
                + "A retained interface vertex in a compressed child face must have both larger witnesses in the common facet. "
                + "The child fold fixes these interface vertices. Refining the old contraction one vertex at a time keeps every comparison in a proper face of either punctured complex."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("relative-cone-facet-attachment-category-two"),
            DeclarationHandle.Create($"{Module}.stable_category_two_of_attachment"),
            H("The attached base gives stable category two"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "The compressed contraction gives a categorical two-cover on an ordinary subdivision of the relative cone retaining the attached base. "
                + "Purity and the second facet at each ridge prevent every old vertex from being dominated. The stable category is two."))),
            DescribeRole.Theorem))));
}
