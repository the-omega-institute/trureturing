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
                    Paragraph(Text("Among positive exposure weights of total mass one, the largest possible guarantee is 4/25. More precisely, add one fourth of the exposure-weighted mean of (n₀²−1/5)² to any guaranteed gain. The result is at most 4/25. The four contrast coordinate directions certify this inequality by testing the two axial channels and the two traceless tangent channels with respective pair weights 2/5 and 3/5.")),
                    Paragraph(Text("In the positive-exposure model, attaining the gain 4/25 forces n₀²=1/5 for each positive exposure. On this cone write z=(n₁+i n₂)/(2n₀). Its modulus is one and reversing an analyzer leaves z unchanged. Its reading is four fifths times (x Re z + y Im z + u Re z² + v Im z²). The normalized menu is optimal precisely when its exposure-weighted moments of z, z², z³ and z⁴ vanish. This follows by expanding the squared reading and testing the coefficients with contrasts supported in one or two coordinates.")),
                    Paragraph(Text("The weighted angular powers of orders zero through four are orthogonal, so the analyzers number at least five. If the menu has exactly five probes in total and all five exposure weights are strictly positive, the resulting square matrices are inverses on both sides. Their diagonal products give each exposure 1/5. Each off-diagonal geometric sum vanishes, forcing the relative azimuth to be a nonidentity fifth root of unity. A regular pentagon on the optimal cone attains the gain."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("signed-threshold-count"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/DirectionalIntensityFrame.signed_threshold_count"),
                H("Five probes reach the signed threshold"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("signedThresholdLaw"),Open,F.Id("reading"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Allow real weights of total mass one. A positive gain requires four strictly positive weights because the readings at those probes must separate all four contrast coordinates. With at most four probes all weights would be positive, and the positive-exposure theorem rules out gain 4/25. Five probes suffice by the equal-weight pentagon.")),
                    Paragraph(Text("Signed weights allow gains above this benchmark. Take four cone probes with azimuths 0, π, π/3 and 4π/3 and weight M/4 each. Give the axial probe weight 1−M. Its reading vanishes, so the two pairs of sine and cosine channels have generalized eigenvalues 2M/25 and 6M/25 relative to Frobenius energy. Thus their minimum grows without bound as M increases."))),
                DescribeRole.Theorem))));
}
