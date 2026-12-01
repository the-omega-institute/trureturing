using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class RelativeConeSolidTorusDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSolidTorus";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The relative derived cone on a staircase solid torus",
        H("The relative derived cone on a staircase solid torus"),
        Blocks(Describe.Lean(
            DescribeId.Create("staircase-solid-torus-relative-cone-cover"),
            DeclarationHandle.Create($"{Module}.stable_two_cover"),
            H("The four-prism solid torus gives a stable categorical two-cover"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/trureturing2026relativeconecovers")),
            Blocks(Paragraph(Text(
                "The staircase triangulation has twelve tetrahedra and a parity colouring. "
                + "For each of its six blue edges, one listed red vertex appears in every "
                + "incident tetrahedron. The conical edge-link criterion then gives the cover."))),
            DescribeRole.Theorem))));
}
