using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class DirectionalIntensityFrameDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which physical directional analyzers retain the largest guaranteed fraction of a small-circle contrast?",
        H("Directional intensities on the four-dimensional space of contrasts"),
        Blocks(
            Paragraph(Text("In coordinates along the circle axis and its tangent plane, a two-phase mean-projector difference has rows (0,x,y), (x,u,v) and (y,v,−u). Its squared Frobenius energy is 2(x²+y²+u²+v²). A unit analyzer n reads the directional intensity nᵀHn. Give a finite menu of analyzers positive exposure weights of total mass one and average the squares of their readings. A menu guarantees gain g when this average dominates g times the Frobenius energy for every contrast H.")),
            Describe.Lean(DescribeId.Create("directional-intensity-frame"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/DirectionalIntensityFrame.directional_intensity_frame"),
                H("Sharp gain and the minimum optimal directional menu"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("frameLaw"),Open,F.Id("reading"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The largest possible guarantee is 4/25. More precisely, add one fourth of the exposure-weighted mean of (n₀²−1/5)² to any guaranteed gain. The result is at most 4/25. The four contrast coordinate directions certify this inequality by testing the two axial channels and the two traceless tangent channels with respective pair weights 2/5 and 3/5.")),
                    Paragraph(Text("Attaining the gain 4/25 forces n₀²=1/5 for each positive exposure. On this cone write z=(n₁+i n₂)/(2n₀). Its modulus is one and reversing an analyzer leaves z unchanged. Its reading is four fifths times (x Re z + y Im z + u Re z² + v Im z²). The normalized menu is optimal precisely when its exposure-weighted moments of z, z², z³ and z⁴ vanish. This follows by expanding the squared reading and testing the coefficients with contrasts supported in one or two coordinates.")),
                    Paragraph(Text("For arbitrary real weights of total mass one, a positive guarantee forces at least four strictly positive exposures: the linear readings on those probes must have trivial common kernel in the four-dimensional contrast space. A menu of at most four probes would therefore have exactly four, all positive. At gain 4/25 its angular powers from zero through four are orthogonal, requiring at least five probes. With exactly five positive analyzers the resulting square matrices are inverses on both sides. Their diagonal products give each exposure 1/5. Each off-diagonal geometric sum vanishes, forcing the relative azimuth to be a nonidentity fifth root of unity. A regular pentagon on the optimal cone attains the gain."))),
                DescribeRole.Theorem))));
}
