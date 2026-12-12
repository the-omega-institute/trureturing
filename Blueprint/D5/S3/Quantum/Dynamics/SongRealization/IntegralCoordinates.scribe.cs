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
                    Paragraph(Text("Song’s Lemma 5.5 gives a rational orthogonal change of coordinates. Here the stacked matrix J with rows Uᵀ and I − UUᵀ is an isometry that sends the rational marked columns U to the selected coordinate vectors and allows additional coordinates. The signed generator J A Jᵀ transports the exponential through J.")),
                    Paragraph(Text("The source-component restriction and denominator clearing follow Song’s §5.3. The generator and its exponential preserve the source component. The phase-one entry at every marked arrival ensures each mark is in that component. Multiplying its restricted generator by a positive common denominator D produces an integral skew matrix with the same support and scales time by D. The marked amplitudes pass from the real exponential to the complex oriented walk with period scale 2π/(√d D)."))),
                DescribeRole.Theorem)),
        []));
}
