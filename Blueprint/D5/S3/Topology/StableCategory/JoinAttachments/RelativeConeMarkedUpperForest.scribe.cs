using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class RelativeConeMarkedUpperForestDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeMarkedUpperForest";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Marked faces of a relative cone base",
        H("Marked faces of a relative cone base"),
        Blocks(Describe.Lean(
            DescribeId.Create("relative-cone-two-cover-from-marked-incidence-forest"),
            DeclarationHandle.Create($"{Module}.two_cover_of_marked_upper_forest"),
            H("A marked incidence forest gives a stable two-cover on the original base"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "Choose marked triangles and tetrahedra whose removal leaves a forest of incidences. "
                + "Each mark lies in an old face from a family whose distinct faces meet in at most one vertex. "
                + "One colour factors through a height-two poset using these containing faces. "
                + "On the other colour the leaf folds of the unmarked incidence graph lift through the exterior flags and contract to the apex."))),
            DescribeRole.Theorem))));
}
