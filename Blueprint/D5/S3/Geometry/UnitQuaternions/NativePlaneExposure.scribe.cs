using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class NativePlaneExposureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much intensity can a coordinate-plane catalogue guarantee?",
        H("The exact gain for a fixed plane catalogue"),
        Blocks(
            Paragraph(Text("Fix h between one half and one. A setting is a real unit ray with a zero coordinate and each squared coordinate in {0,1,h,1−h}. An observation reads nᵀHn on the four-dimensional small-circle contrast space. Settings receive nonnegative exposure of total mass one. A gain g is guaranteed if the mean squared reading is at least g times the squared Frobenius norm for every contrast.")),
            Describe.Lean(DescribeId.Create("native-plane-exposure"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/NativePlaneExposure.sharp_native_plane_exposure"),
                H("Two bounds and a seven-slot exposure"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("nativePlaneLaw"),Open,F.Id("reading"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The greatest guaranteed gain is the smaller of 2h(1−h)/3 and h/(5h+1). This holds over arbitrary finite catalogues drawn from the allowed rays. Seven slots attain it for every h. The theorem allows repeated rays and zero exposures. At h=1/2 the gain is 1/7, and at h=1 it is zero.")),
                    Paragraph(Text("Test the four coordinate contrasts. On each allowed ray, the squared responses of the two axial contrasts together with the off-diagonal equatorial contrast sum to at most 4h(1−h). A second weighted bound gives h/(5h+1). Both bounds survive the weighted sum because all exposures are nonnegative.")),
                    Paragraph(Text("For h<1 put d=h(1−h) and let g be the smaller bound. Write a=√(1−h) and b=√h. Spend total exposure g/d equally over (a,±b,0) and (a,0,±b), and total g/(2d) equally over (0,b,±a). The remaining exposure sits on (0,1,0). Sign pairing cancels cross terms and the four diagonal contrast responses give the required gain. At h=1 the catalogue consists of coordinate axes and the zero guarantee is attained."))),
                DescribeRole.Theorem))));
}
