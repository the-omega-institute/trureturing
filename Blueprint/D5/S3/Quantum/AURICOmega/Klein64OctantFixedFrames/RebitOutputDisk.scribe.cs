using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames;

internal sealed class RebitOutputDiskDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The attainable one-site readout after a normalized-square step.",
        H("A sharp one-rebit output disk"),
        Blocks(
            Describe.Lean(DescribeId.Create("reaches-iff-disk"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitOutputDisk.reaches_iff_disk"),
                H("The reachable X and Z components form a closed disk"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/LinearAlgebra/wootters2012entanglementsharing")),
                Blocks(
                    Paragraph(Text(
                        "Take at least two rebits and fix all initial real rank-one product statistics "
                        + "to those of the uniform state. Positive semidefiniteness and those statistics "
                        + "give trace one. Keep the computational diagonal, multiply off-diagonal entries "
                        + "by c, and divide the square by its trace.")),
                    Paragraph(Text(
                        "With m the dimension of one block conditioned on the first bit, the exact "
                        + "radius in the X and Z plane is c²(m−2)/(4+c²(m−2)). The two-rebit case and "
                        + "zero retention both give the origin. The formula holds for all real c. "
                        + "A dephasing mixture uses c between zero and one.")),
                    Paragraph(Text(
                        "Apply the paired purity bound to the two conditional blocks. Squared "
                        + "cross-block entries cancel in the Z numerator and enter the denominator. "
                        + "The bound is attained by one rank-two Wootters block and one uniform block. "
                        + "Their product statistics agree with the uniform state. Mix the attaining "
                        + "state with the uniform state to fill the radii, and conjugate by a real "
                        + "orthogonal matrix on the first site to obtain every direction."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-cross-energy-endpoints"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitOutputDisk.actual_cross_energy_endpoints"),
                H("The actual cross-block energy tightens the vertical endpoint"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take a symmetric real frame with two equally sized nonempty sectors and "
                        + "constant nonzero diagonal a. Suppose U bounds the trace of the square of "
                        + "either diagonal block. Let D be the sum of the squared diagonal entries "
                        + "in one sector, K = U − D, and e the sum of squares in the upper cross block. "
                        + "The absolute Z output after retention c and normalized squaring is at most "
                        + "c²K/(2D+c²(K+2e)). This quantity is at most the radius obtained by setting e to zero.")),
                    Paragraph(Text(
                        "When c is nonzero and K is positive, the two radii agree exactly when every entry "
                        + "of the cross block is zero. The radius using e is strictly smaller exactly "
                        + "when the cross block has a nonzero entry.")),
                    Paragraph(Text(
                        "When c is nonzero and K is positive, equality at the bound using e holds "
                        + "exactly when one sector has trace of the square U and the other is a times "
                        + "the identity. Saturation in the first sector gives the positive endpoint, "
                        + "and saturation in the second gives the negative endpoint. Equality at the "
                        + "radius calculated with e set to zero also requires the cross block to vanish."))),
                DescribeRole.Theorem)),
        []));
}
