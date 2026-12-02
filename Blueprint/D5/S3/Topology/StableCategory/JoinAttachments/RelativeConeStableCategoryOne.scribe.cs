using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class RelativeConeStableCategoryOneDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeStableCategoryOne";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Stable category one of a relative cone",
        H("Stable category one of a relative cone"),
        Blocks(Describe.Lean(
            DescribeId.Create("relative-cone-stable-category-one"),
            DeclarationHandle.Create($"{Module}.stable_category_one_iff_deletions_to_discrete"),
            H("Dominated deletions characterize stable category one on the original base"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "The first relative derived cone has a categorical lower cover of size one at some ordinary subdivision depth exactly when dominated deletions reduce its retained base to singleton faces. "
                + "At a terminal base, projecting away isolated vertices transfers a one-cover at the same depth. "
                + "A surviving edge contradicts the all-depth rigidity lower bound. "
                + "For a discrete terminal base, the contraction to the apex gives a one-cover at depth zero."))),
            DescribeRole.Theorem))));
}
