using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.OctantRestart;

internal sealed class OctantRestartCoordinatesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/UnitQuaternions/OctantRestart/Coordinates.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026octantrestart");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Projective coordinates for corner and central returns", H("Projective coordinates for corner and central returns"), Blocks(
            Result("marked-octant-corner", "marked_corner_projective_map", "The marked edge-sum corner map", "Take the first child of the actual integer subdivision. Iterating the edge-sum rule gives columns with first coordinates one, n and n. Normalizing their coordinate sum gives the local projective map."),
            Result("opposite-edge-center", "central_projective_map", "The opposite-edge central map", "Label each central child column by its opposite vertex as in the source. This cyclic reordering of the boundary traversal columns gives a centered scaling by minus one half at each step. The theorem identifies the projective map of the actual repeated edge sums."))));

    private static DocumentBlock Result(string id, string declaration, string title, string content) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Owner + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(content))),
            DescribeRole.Theorem);
}
