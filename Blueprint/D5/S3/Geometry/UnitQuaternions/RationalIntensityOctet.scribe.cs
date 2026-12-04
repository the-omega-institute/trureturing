using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class RationalIntensityOctetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How many exact rational directional analyzers attain the optimal transfer?",
        H("The arithmetic cost of rational rank-one projectors"),
        Blocks(
            Paragraph(Text("Each instrument reads nᵀHn along a unit ray n. Its calibration is the matrix nnᵀ in the prescribed axis and tangent coordinates. Rational calibration means all nine matrix entries are rational. A finite menu carries positive exposure weights of sum one. The target is the uniform lower gain 4/25 in squared Frobenius energy on the small-circle contrast space.")),
            Describe.Lean(DescribeId.Create("rational-intensity-octet"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/RationalIntensityOctet.rational_intensity_octet"),
                H("Exactly eight rationally calibrated analyzers suffice"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("rationalMenuLaw"),Open,F.Id("reading"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The optimal cone has n₀²=1/5. On it rational projector entries are equivalent to rational real and imaginary parts of z=(n₁+i n₂)/(2n₀). The real optimality theorem forces the first four positive and negative weighted moments of these unit azimuths to vanish. A rational unit azimuth has a lift (a+ib)/c with c positive and both c and a+b odd. This follows by dividing out factors of two from a²+b²=c² using squares modulo four.")),
                    Paragraph(Text("Form the integral Gaussian polynomial P(X)=∏(cᵢX−aᵢ−ibᵢ), indexed by the menu of N rays. For N=5, 6 or 7 the interval of powers in z^{−(N−4)}P(z) lies between −4 and 4. The mean of this expression is zero by its roots and equals the coefficient at N−4 by the moments. Reducing the Gaussian coefficients modulo two with i↦1 gives (X+1)ᴺ. Its corresponding coefficient is 5, 15 or 35 reduced modulo two, hence one. The contradiction permits arbitrary positive real exposure weights and repeated directions.")),
                    Paragraph(Text("Eight distinct azimuths attain the gain. Use ±1 at exposure 39/256 each, ±i at 11/144 each, and the four independent sign choices (±3±4i)/5 at 625/4608 each. The exposures sum to one. Their moments of orders one through four vanish exactly. Lifting to the optimal cone gives rational projector entries for every direction."))),
                DescribeRole.Theorem))));
}
