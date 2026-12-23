using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class CoaxialOrbitStabilityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How far apart can equal-norm quaternions be when all five coaxial readings nearly agree?",
        H("A square-root error scale for reconstructing a quaternion orbit"),
        Blocks(
            Paragraph(Text("Fix the y and z axes and the three pairwise coordinate bisectors. Let B(p,n) be the normalized projection of the quaternion-conjugated direction back onto its prepared line. Let N be the common squared norm of p and q. When N is zero both signals vanish, so the totalized readout gives zero distance. A common norm is necessary for this estimate. Scalar signals 1 and 2 have identical normalized readings along every nonzero axis and squared orbit distance one. The squared orbit distance takes the minimum squared Euclidean distance from p to q, −q, q* and −q*. The four choices account for the two independent signs of the scalar and imaginary parts.")),
            Describe.Lean(DescribeId.Create("coaxial-orbit-stability"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/CoaxialOrbitStability.coaxial_orbit_stability"),
                H("Global upper bound and unit-norm lower examples"),
                StatementSource.FromAuthor(Disp(Seq(D(0), Sp, Le, Sp, F.Id("e"), Sp, Implies, Sp, F.Id("S"), Open, F.Id("e"), Comma, Sp, F.Id("B"), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The law S uses an absolute error allowance e in each of the five scalar readings. If the readout differences do not exceed e, the squared orbit distance is at most the smaller of 2N and ((55+√40790)/12)Ne. Conversely, for each e between zero and two there is a unit signal whose readings differ from the scalar identity by at most e, with equality on the y axis. Its squared orbit distance from the identity is exactly 2(1−√(1−e/2)), which is at least e/2. Taking ordinary distances gives the sharp global exponent one half.")),
                    Paragraph(Text("Let H be the difference of the two imaginary-vector outer products. The readout differences give five bounded linear defects of H, with one factor of the squared line length. In the exact design the common kernel is spanned by a nonsingular matrix T. The noisy equations bound all the entries of H−sT for a suitable scalar s. Because H has a kernel vector, invertibility of T bounds s and hence all six coefficients of H. Equal total norm then controls the squared scalar discrepancy. The imaginary discrepancy uses the inner product of the two imaginary vectors to choose their relative sign.")),
                    Paragraph(Text("For the lower family take the identity and the unit quaternion with first imaginary coordinate t and scalar component √(1−t²), where t²=e/2. Both directions of the imaginary sign have squared distance at least t² from the identity. The normalized readings change by at most 2t². Thus small deviations close to a scalar signal realize the square-root scale. With δ=Ne/2, the six entry bounds in xx, yy, zz, xy, xz, yz order are (43,49,49,58,58,12)δ/6. The trace bound is 55δ/6, and the squared Frobenius bound is 20395(δ/6)². These estimates give the stated coefficient. The independent cap 2N follows from the exact orbit distance by dropping two nonnegative absolute products."))),
                DescribeRole.Theorem))));
}
