using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.PlanarIncidence;

internal sealed class StraightLineEulerDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/PlanarIncidence/StraightLineEuler.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/paperlib2026planarmaps");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a finite simple graph with an injective strict straight-line planar drawing in the complex plane, the rotation scheme ordering outgoing darts counterclockwise satisfies the planar-map Euler equation.",
        H("Straight-line drawings yield planar rotation schemes"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "isPlanarMap_geomCCWRotationScheme"),
                H("Straight-line drawings yield planar rotation schemes"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For a finite simple graph with an injective strict straight-line planar drawing in the complex plane, the rotation scheme ordering outgoing darts counterclockwise satisfies the planar-map Euler equation."))), DescribeRole.Theorem))));
}
