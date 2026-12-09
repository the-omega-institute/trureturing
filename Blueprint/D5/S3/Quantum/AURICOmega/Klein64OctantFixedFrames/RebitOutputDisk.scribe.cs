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
                        + "constant diagonal a. Let D be the sum of the squared diagonal entries "
                        + "in one sector, K = U − D ≥ 0, and e the sum of squares in the upper cross block. "
                        + "Write p and q for the off-diagonal squared energies of the two diagonal blocks. "
                        + "They equal the respective traces of the squared blocks minus D.")),
                    Paragraph(Text(
                        "Put t = c², B = 2D + 2te, d = |p−q| and G = B(K−d)+tK(p+q−d). "
                        + "The actual radius is R = tK/(B+tK). The bound |Z| ≤ R holds exactly "
                        + "when c = 0, when K = 0 and p = q, or when K > 0 and G ≥ 0. "
                        + "The condition |p−q| ≤ K guarantees the bound. Shared energy in both "
                        + "sectors can also give the bound with d > K.")),
                    Paragraph(Text(
                        "The radius R is at most the radius R₀ = tK/(2D+tK) with the cross energy "
                        + "set to zero. They agree exactly when c = 0, K = 0, or the upper cross block "
                        + "vanishes. R < R₀ exactly when c is nonzero, K is positive, and the upper "
                        + "cross block has a nonzero entry. Either radius is zero exactly when "
                        + "c = 0 or K = 0. Zero retention gives Z = 0.")),
                    Paragraph(Text(
                        "When c and K are nonzero and B > 0, the equality |Z| = R holds exactly "
                        + "when G = 0. The endpoint is positive for p > q and negative for q > p. "
                        + "One sector can have off-diagonal energy K and the other zero, or "
                        + "d > K and B(d−K) = tK(p+q−d). Equality |Z| = R₀ holds exactly "
                        + "when G + 2ted = 0.")),
                    Paragraph(Text(
                        "When c and K are nonzero and B = 0, both radii equal 1 and Z = (p−q)/(p+q). "
                        + "The endpoint +1 occurs exactly when p > 0 and q = 0, and −1 exactly "
                        + "when p = 0 and q > 0. Lean real division gives Z = 0 when p = q = 0. "
                        + "This covers empty sectors, where K = U and the radii are c²U/(c²U).")),
                    Paragraph(Text(
                        "With a = c = 1 and zero cross blocks, take two 2 by 2 blocks "
                        + "with diagonal 1 and off-diagonal entries 2 and 1 respectively. "
                        + "These give p = 8, q = 2, B = 4 and Z = 3/7. The choices "
                        + "K = 5, 3 and 1 give R = 5/9, 3/7 and 1/5 respectively. The "
                        + "bound can be strict, exact or false while the same imbalance exceeds K.")),
                    Paragraph(Text(
                        "If both diagonal blocks are the all-ones 2 by 2 matrix and the cross "
                        + "blocks vanish, a = c = 1 and U = 3 give p = q = 2 > K = 1, "
                        + "Z = 0 and R = 1/5. The imbalance bound permits this input with "
                        + "both individual sector energies above K.")),
                    Paragraph(Text(
                        "Symmetry makes the cross blocks transposes. With diagonal blocks J₂ "
                        + "and I₂, upper cross block diag(1,0), lower cross block zero, "
                        + "a = c = 1 and U = 4 give Z = 1/3 and R = 1/4 even though "
                        + "G = 0. The common diagonal also matters. With singleton sectors, "
                        + "A = diag(1,0), a = U = 1 and c = 0 give Z = 1 and both radii zero."))),
                DescribeRole.Theorem)),
        []));
}
