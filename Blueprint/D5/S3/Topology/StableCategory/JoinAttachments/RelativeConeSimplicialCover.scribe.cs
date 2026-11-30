using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class RelativeConeSimplicialCoverDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSimplicialCover";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Simplicial covers of prescribed relative cones",
        H("Simplicial covers of prescribed relative cones"),
        Blocks(Describe.Lean(
            DescribeId.Create("simplicial-cover-transfers-relative-cone-two-cover"),
            DeclarationHandle.Create($"{Module}.two_cover_of_simplicial_cover"),
            H("Two-cover certificates lift through simplicial coverings"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "Each nonempty simplex lifts uniquely through a prescribed lift of one of its vertices. "
                + "Lift the complement fence in both directions and lift each contiguous comparison "
                + "inside the common image simplex. The nested carriers lift at the terminal vertex maps. "
                + "These data give a categorical two-cover at ordinary depth two on the original upstairs triangulation."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("simplicial-cover-preserves-relative-cone-exact-stable-two"),
                DeclarationHandle.Create($"{Module}.stable_category_two_above_undominated_base"),
                H("The all-depth lower bound also lifts from an undominated base"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
                Blocks(Paragraph(Text(
                    "A domination upstairs projects to a domination downstairs. "
                    + "Injectivity on an upstairs simplex then identifies the original vertex with its proposed dominator. "
                    + "Nonisolated vertices stay nonisolated, so the same rigidity theorem applies at every ordinary depth."))),
                DescribeRole.Theorem))));
}
