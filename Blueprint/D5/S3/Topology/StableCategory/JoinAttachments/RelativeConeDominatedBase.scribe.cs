using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class RelativeConeDominatedBaseDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeDominatedBase";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dominated deletions of a relative cone base",
        H("Dominated deletions of a relative cone base"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("relative-cone-covers-under-dominated-deletion"),
                DeclarationHandle.Create($"{Module}.coneCoverAt_iff_of_deletions"),
                H("Dominated base deletions preserve categorical cover sizes at every depth"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
                Blocks(Paragraph(Text(
                    "Adjoin the dominator on each old support containing the deleted vertex, then erase the vertex. "
                    + "Apply the same comparisons to the exterior flags. "
                    + "The smaller cone retracts from the original cone through a finite fence, and the fence lifts through each ordinary subdivision."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("original-relative-cone-stable-category-two-via-deletions"),
                DeclarationHandle.Create($"{Module}.stable_category_two_of_deletions_to_undominated_base"),
                H("A nontrivial strongly minimal base of dimension at most two gives stable category two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
                Blocks(Paragraph(Text(
                    "If dominated deletions leave a nonempty base of dimension at most two without isolated or dominated vertices, "
                    + "the original relative cone has stable category two. "
                    + "The upper bound uses the triangle antichain, and the lower bound fixes distinct original vertices through all subdivision depths."))),
                DescribeRole.Theorem))));
}
