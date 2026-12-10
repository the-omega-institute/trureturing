using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.SongRealization;

internal sealed class IntegralCoordinatesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/SongRealization/IntegralCoordinates.";
    private static readonly LibraryNoteRef Song =
        LibraryNoteRef.Create("D5/L/QuantumRouting/song2026mixedtransfer");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The marked orbit yields a connected integral skew matrix with the same normalized phase-one times between the source and marked vertices.",
        H("Connected integral skew coordinates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("song-integral-coordinates"),
                DeclarationHandle.Create(Prefix + "songIntegralCoordinateRealization"),
                H("The integral source component"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Song),
                Blocks(
                    Paragraph(Text("This implements the coordinate and source-component steps of Song’s §5.3 following Lemma 5.5. For the rational marked columns U, the stacked matrix J with rows Uᵀ and I − UUᵀ is an isometry and sends those columns to the selected coordinate vectors. The signed generator J A Jᵀ transports the exponential through J. The isometric embedding allows additional coordinates.")),
                    Paragraph(Text("The generator and its exponential preserve the source component. The phase-one entry at every marked arrival ensures each mark is in that component. Multiplying its restricted generator by a positive common denominator D produces an integral skew matrix with the same support and scales time by D. The marked amplitudes pass from the real exponential to the complex oriented walk with period scale 2π/(√d D)."))),
                DescribeRole.Theorem)),
        []));
}
