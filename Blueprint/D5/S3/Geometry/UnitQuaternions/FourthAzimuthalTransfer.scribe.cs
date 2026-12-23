using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class FourthAzimuthalTransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much directional sensitivity survives a fixed fourth azimuthal moment?",
        H("The sharp response at a prescribed angular imbalance"),
        Blocks(
            Paragraph(Text("Each unit direction n reads nᵀHn on the four-dimensional small-circle contrast space. A finite menu with nonnegative weights of sum one guarantees g when its mean squared intensity is at least g times the squared Frobenius norm for every contrast. Away from the axial poles each ray contributes its fourth azimuthal phase. At a pole the azimuth is undefined and the instrument carries a chosen label in the closed unit disk. Write z for the weighted fourth moment and M for its modulus.")),
            Describe.Lean(DescribeId.Create("fourth-azimuthal-transfer"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/FourthAzimuthalTransfer.sharp_fourth_azimuthal_transfer"),
                H("The exact response curve and an attaining finite menu"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("fourthMomentLaw"),Open,F.Id("reading"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For M from zero to 5/13 the largest guaranteed gain is 2(1+√(1−M²))/25. From 5/13 to one it is (1−M)/4. Every prescribed complex z of modulus at most one has an attaining menu on eight slots with unit pole labels. Zero weights and coincident rays are allowed. The gains at M=0, 5/13 and 1 are 4/25, 2/13 and zero.")),
                    Paragraph(Text("Rotate the ray coordinates to make their fourth moment real and nonnegative. The fourth moment acquires four times the rotation angle, while the Frobenius norm and the guaranteed gain are invariant. The squared cosine and sine of twice the azimuth split the exposures into masses p=(1+M)/2 and q=(1−M)/2. At an axial pole the real part of its rotated label supplies the corresponding split. Tests in the four coordinate contrasts bound two tangent responses and an axial trace. Cauchy–Schwarz compresses the transverse lengths in each group to their root mean squares.")),
                    Paragraph(Text("For M<1 put R=√(p/q). The scaled coordinates satisfy 0≤x≤R, 0≤y≤1 and g/q≤min{x(R−x)+y(1−y),x²/2,y²/2}. Two quarter-turn orbits separated by π/4 realize these three bounds at transverse squared coordinates x/R and y. If R≤3/2, the optimum occurs at x=y=2(1+R)/5. Above this threshold x=y=1 is optimal and the smaller orbit lies on the equator. At M=1 the smaller angular mass vanishes, giving a blind tangent contrast. Inverse rotation realizes the prescribed argument of z for all M."))),
                DescribeRole.Theorem))));
}
