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
                DescribeId.Create("real-matrix-cast"),
                DeclarationHandle.Create(Prefix + "realMatrix"),
                H("Cast a rational square matrix to the reals"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Song),
                Blocks(Paragraph(Text("Apply the canonical rational-to-real ring homomorphism to each matrix entry before taking the exponential."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("real-vector-cast"),
                DeclarationHandle.Create(Prefix + "realVector"),
                H("Cast a rational vector to the reals"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Song),
                Blocks(Paragraph(Text("Cast each rational coordinate to the corresponding real coordinate."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("real-vector-dot-product"),
                DeclarationHandle.Create(Prefix + "realVector_dot"),
                H("The real cast preserves dot products"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Song),
                Blocks(Paragraph(Text("The dot product of two cast vectors equals the real cast of their rational dot product because the ring homomorphism preserves the finite sum of coordinate products."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cosine-orbit-index"),
                DeclarationHandle.Create(Prefix + "OrbitIndex"),
                H("Eight orbit coordinates per supported frequency"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Song),
                Blocks(Paragraph(Text("Index the orbit by a coordinate in the eight-dimensional skew block, formed from two copies of the four quaternion coordinates, and a frequency from the support of the cosine weights."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("rational-frame-gram"),
                DeclarationHandle.Create(Prefix + "rationalFrameGram"),
                H("The orthonormal frame has identity Gram matrix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Song),
                Blocks(Paragraph(Text("Place the rational vectors in the columns of a matrix U. Each entry of UᵀU is the dot product of its indexed columns, so the orthonormality hypothesis gives UᵀU = I."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("song-rational-orbit"),
                DeclarationHandle.Create(Prefix + "songRationalOrbit"),
                H("Rational orbit with exact phase-one times"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Song),
                Blocks(
                    Paragraph(Text("This is the phase-one part of Song’s Lemma 5.4. Use the skew quaternion blocks of Lemma 5.3, with a positive rational squared scale d, and the matrix exponential formula (5.4). A four-square representation of each nonnegative rational coefficient gives a rational starting vector of the prescribed squared block norm. The same four-square theorem produces the entries of the rational skew block.")),
                    Paragraph(Text("Cast to real matrices for the exponential. At a marked angle divided by √d, each block has rational coefficients by the harmonic identities. The resulting orbit inner products equal the cosine polynomial at differences, so the marked frame is orthonormal. Measured from its zero-class vector, the modulus-one inner products occur precisely at the marked classes after normalization by 2π/√d and have value +1."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("matrix-exponential-complex-cast"),
                DeclarationHandle.Create(Prefix + "mapMatrix_real_exp"),
                H("The real-to-complex cast commutes with the matrix exponential"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Song),
                Blocks(Paragraph(Text("The entrywise real-to-complex map is a continuous ring homomorphism on square matrices. It carries the real matrix exponential to the complex exponential of the cast matrix."))),
                DescribeRole.Theorem)),
        []));
}
