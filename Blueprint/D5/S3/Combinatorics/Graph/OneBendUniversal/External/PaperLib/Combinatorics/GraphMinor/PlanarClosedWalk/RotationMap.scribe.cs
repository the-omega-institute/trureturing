using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk;

internal sealed class RotationMapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/GraphMinor/PlanarClosedWalk/RotationMap.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/paperlib2026planarmaps");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite graph rotation scheme is a planar map exactly when the signed integer count card(vertices) minus card(edges) plus faceCount equals twice compCount. The face count includes an additional face for each isolated vertex.",
        H("Euler characterization of a rotation map"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "isPlanarMap_iff"),
                H("Euler characterization of a rotation map"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A finite graph rotation scheme is a planar map exactly when the signed integer count card(vertices) minus card(edges) plus faceCount equals twice compCount. The face count includes an additional face for each isolated vertex."))), DescribeRole.Theorem))));
}
