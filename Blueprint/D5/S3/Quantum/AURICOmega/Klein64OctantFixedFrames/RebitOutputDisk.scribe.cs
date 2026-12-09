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
                        "Take a symmetric real frame with two equally sized finite sectors and "
                        + "constant diagonal a. Suppose U bounds the trace of the square of "
                        + "either diagonal block. Let D be the sum of the squared diagonal entries "
                        + "in one sector, K = U − D, and e the sum of squares in the upper cross block. "
                        + "The sector cap gives K ≥ 0 because each sector trace is D plus the sum "
                        + "of its squared off-diagonal entries. For nonempty sectors with c nonzero "
                        + "and K positive, require 2D + 2c²e > 0. The absolute Z output after "
                        + "retention c and normalized squaring is at most "
                        + "c²K/(2D+c²(K+2e)). This quantity is at most the radius obtained by setting e to zero.")),
                    Paragraph(Text(
                        "The two radii agree exactly when c = 0, K = 0, or the upper cross block "
                        + "vanishes. The radius using e is strictly smaller exactly when c is nonzero, "
                        + "K is positive, and the upper cross block has a nonzero entry. Each radius "
                        + "is zero exactly when c = 0 or K = 0, and either case gives Z = 0.")),
                    Paragraph(Text(
                        "When c is nonzero and K is positive, equality at the bound using e holds "
                        + "exactly when one sector has trace of the square U and the other is a times "
                        + "the identity. Saturation in the first sector gives the positive endpoint, "
                        + "and saturation in the second gives the negative endpoint. Equality at the "
                        + "radius calculated with e set to zero also requires the cross block to vanish.")),
                    Paragraph(Text(
                        "In the nonempty positive-radius case, the trace of the squared retained "
                        + "matrix is at least 2D + 2c²e. Either a nonzero diagonal or positive "
                        + "cross energy gives the required positivity. At zero retention the two "
                        + "diagonal contributions to the Z numerator match. At zero cap energy both "
                        + "sector off-diagonal energies vanish, so the numerator is again zero. "
                        + "These two conclusions use Lean real division at zero trace as well.")),
                    Paragraph(Text(
                        "With empty sectors "
                        + "the sums and the Z readout are zero, K = U, and each radius is c²U/(c²U). "
                        + "Lean real division gives zero when c = 0 or U = 0, and one otherwise. "
                        + "At radius one, neither sector trace reaches U and neither signed endpoint is attained.")),
                    Paragraph(Text(
                        "The following examples use exact rational arithmetic. Symmetry makes the "
                        + "two cross blocks transposes, so their contributions to "
                        + "the trace add as 2e. With diagonal blocks the all-ones 2 by 2 matrix and I₂, "
                        + "upper cross block diag(1, 0), and lower cross block zero, c = 1 and U = 4 "
                        + "give Z = 1/3 while the proposed bound gives 1/4.")),
                    Paragraph(Text(
                        "The positive denominator contribution is needed for saturation. At a = 0, take the two diagonal "
                        + "blocks to be the 2 by 2 exchange matrix and the zero matrix, with both cross "
                        + "blocks zero. With c = 1 and U = 3 the Z output and radius are both 1, "
                        + "while the first sector has trace of the square 2.")),
                    Paragraph(Text(
                        "The common diagonal gives both sectors the same baseline D, which cancels "
                        + "in the numerator. With singleton sectors and A = diag(1, 0), the choices "
                        + "a = U = 1 and c = 0 satisfy both trace caps but give Z = 1 with both radii zero.")),
                    Paragraph(Text(
                        "The two caps bound the off-diagonal energy in each sector by K. With "
                        + "diagonal blocks J₂ and I₂, where J₂ has all entries one, and zero cross "
                        + "blocks, a = c = 1 and U = 2 satisfy only the second cap. "
                        + "The trace of the first block squared is 4 and Z = 1/3 with both radii zero. "
                        + "Swapping sectors gives Z = −1/3 when only the first cap holds."))),
                DescribeRole.Theorem)),
        []));
}
