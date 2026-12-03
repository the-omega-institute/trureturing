using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class CoaxialHurwitzFingerprintDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which quaternion rotations remain indistinguishable if preparation and readout share one line?",
        H("Six coaxial lines recover the conjugate pair"),
        Blocks(
            Paragraph(Text("Let p be a nonzero real quaternion, N its squared norm, and v its imaginary part. A readout along a unit vector n projects the imaginary part of p(0,n)p* onto n and divides by N. For a nonunit line representative the definition also divides by its squared length. Write B(p,n) for this scalar and r(p,n)=Re(p)²+(v·n)² for the radius of the phase-blind pilot.")),
            Describe.Lean(DescribeId.Create("coaxial-hurwitz-fingerprint"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/CoaxialHurwitzFingerprint.coaxial_fingerprint"),
                H("Projection, indistinguishability and transverse native readings"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("N"), Sp, Gt, Sp, D(0), Sp, Implies, Sp,
                    F.Id("F"), Open, F.Id("p"), Comma, Sp, F.Id("B"), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The law F has three parts. First, at a unit n, B(p,n)=1−2|v×n|²/N=2r(p,n)/N−1. Expanding the actual Hamilton product gives the quadratic numerator, and the sum of the squared perpendicular and parallel components gives the second expression.")),
                    Paragraph(Text("Second, for another signal q of the same norm, equality on the three coordinate lines and their three pairwise bisectors is equivalent to p being one of q, −q, q* or −q*. This condition is also equivalent to equality on every line. Summing the three coordinate measurements first gives the square of the scalar part. Subtracting gives the three squares of the imaginary components. Each bisector then gives one pairwise product. Together these recover the imaginary vector up to a common sign, including when some components vanish. Scalar sign and vector sign account for the four possibilities, which can coincide.")),
                    Paragraph(Text("Third, feed the rotor (1,t,0,0) to the gate whose left and right addresses are the same native trigram. Its three imaginary signs conjugate the x-axis to a signed y or z axis. Reversing all three signs interchanges the two transverse axes. The absolute difference of the two scalar readings is [2t²/(1+t²)] |n_y²−n_z²|. This identity includes t=0 and directions with equal squared transverse coordinates."))),
                DescribeRole.Theorem))));
}
