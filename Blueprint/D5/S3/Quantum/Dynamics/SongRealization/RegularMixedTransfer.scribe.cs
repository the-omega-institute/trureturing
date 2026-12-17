using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.SongRealization;

internal sealed class RegularMixedTransferDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/SongRealization/RegularMixedTransfer.";
    private static readonly LibraryNoteRef Song =
        LibraryNoteRef.Create("D5/L/QuantumRouting/song2026mixedtransfer");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every Song-admissible set has a connected regular oriented realization of positive degree.",
        H("Complete transfer times in connected regular mixed graphs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("song-oriented-realization"),
                DeclarationHandle.Create(Prefix + "orientedRealization"),
                H("Song’s oriented sufficiency implication"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Song),
                Blocks(
                    Paragraph(Text("Song’s Theorem 1.1 (iv) → (ii), phase +1 case, is the prior result proved here. Combine the rational orbit, integral coordinates and weighted selection. For each normalized class there is a unique marked destination, all transfers from the source have phase +1, and no other destinations transfer.")),
                    Paragraph(Text("The source returns to its coordinate line precisely at normalized class zero. The positive such times are positive integer multiples of the chosen period, which is itself a return of phase +1. The complete normalized image is the input set."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("song-regular-mixed-sufficiency"),
                DeclarationHandle.Create(Prefix + "songRegularOrientedTimeRealization"),
                H("Unconditional regular mixed sufficiency"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Song),
                Blocks(
                    Paragraph(Text("Apply the frozen song_regular_oriented_realization to orientedRealization. The witness has connected regular support of positive degree, least positive line return with phase +1, and the full prescribed set of normalized times. In Song’s convention the signed adjacency A gives Hermitian adjacency H = iA and propagator exp(tA), so the oriented witness is a mixed graph witness.")),
                    Paragraph(Text("This covers every input of Question 4’s connected regular mixed branch. Theorem 1.1 (i) → (iv) supplies the necessity citation for general connected mixed graphs and hence their regular subclass."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("song-2026-connected-regular-mixed-transfer"),
                    ResolutionKind.Proved))),
        []));
}
