using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.PlanarIncidence;

internal sealed class StraightLineRotationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/PlanarIncidence/StraightLineRotation.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/paperlib2026planarmaps");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a finite graph with a strict straight-line planar drawing, the directed edges leaving each vertex are ordered cyclically by the complex arguments of their nonzero direction vectors. The resulting rotation scheme keeps each outgoing dart in its vertex fiber.",
        H("Angular rotation of a straight-line drawing"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "geomCCWRotationScheme"),
                H("Angular rotation of a straight-line drawing"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For a finite graph with a strict straight-line planar drawing, the directed edges leaving each vertex are ordered cyclically by the complex arguments of their nonzero direction vectors. The resulting rotation scheme keeps each outgoing dart in its vertex fiber."))), DescribeRole.Definition))));
}
