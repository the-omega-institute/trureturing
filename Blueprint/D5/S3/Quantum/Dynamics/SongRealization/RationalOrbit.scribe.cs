using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.SongRealization;

internal sealed class RationalOrbitDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.";
    private static readonly LibraryNoteRef Song =
        LibraryNoteRef.Create("D5/L/QuantumRouting/song2026mixedtransfer");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "All marked points are rational orthonormal vectors on one finite skew orbit.",
        H("Rational orthonormal marked orbit"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("song-rational-orbit"),
                DeclarationHandle.Create(Prefix + "songRationalOrbit"),
                H("Rational orbit with exact phase-one times"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Song),
                Blocks(
                    Paragraph(Text("This is the phase-one part of Song’s Lemma 5.4. Use the skew quaternion blocks of Lemma 5.3, with a positive rational squared scale d, and the matrix exponential formula (5.4). A four-square representation of each nonnegative rational coefficient gives a rational starting vector of the prescribed squared block norm. The same four-square theorem produces the entries of the rational skew block.")),
                    Paragraph(Text("Cast to real matrices for the exponential. At a marked angle divided by √d, each block has rational coefficients by the harmonic identities. The resulting orbit inner products equal the cosine polynomial at differences, so the marked frame is orthonormal. Measured from its zero-class vector, the modulus-one inner products occur precisely at the marked classes after normalization by 2π/√d and have value +1."))),
                DescribeRole.Theorem)),
        []));
}
