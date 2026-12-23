using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class PairedFrameCorrectionMenuDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How many left corrections remove the mismatch between the two frames?",
        H("A common right address leaves four possible correction targets"),
        Blocks(
            Paragraph(Text("Both normalized endpoint quaternions carry the same left and right native gate. Choose a menu of unit left-correction quaternions before the gate is known. After seeing its address, select the most favorable menu entry. The score is the squared quaternion dot product of the first frame and the corrected second frame.")),
            Describe.Lean(DescribeId.Create("paired-frame-correction-menu"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/PairedFrameCorrectionMenu.paired_frame_correction_menu"),
                H("A common right address leaves four possible correction targets"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("g"), Comma, Sp, F.Id("corrector"), Open, F.Id("g"), Close, Sp, Eq, Sp, F.Id("T"), Open, F.Id("g"), Close, Sp, Land, Sp,
                    Open, Forall, Sp, F.Id("q"), Comma, Sp, F.Id("frameScore"), Open, F.Id("q"), Comma, F.Id("g"), Close, Sp, Eq, Sp,
                    F.Id("squaredOverlap"), Open, F.Id("q"), Comma, F.Id("corrector"), Open, F.Id("g"), Close, Close, Close, Sp, Land, Sp,
                    F.Id("menuLaw"), Open, F.Id("corrector"), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Write the three signs of the left address as a, b and d. Let c equal 180/181 and s equal 19/181. The four coordinates of T(g) are c, zero, s times (a b + d)/2, and s times (a d − b)/2. For every quaternion q, the score on the corrected prepared frame equals the squared overlap of q with T(g). The shared paired-frame construction uses the unit squared norm of the native right address. Multiplying the first frame by the conjugate of the second therefore cancels the common right gate and gives the four lifts c plus or minus s times j, and c plus or minus s times k. Every target occurs among the 64 addresses.")),
                    Paragraph(Text("With one, two, three and four available unit corrections the largest achievable worst-address squared scores are respectively c squared, one half of one plus c squared, the same midpoint value, and one. The identity realizes the first value. Two normalized sums of adjacent targets realize the middle values. Choosing the targets themselves gives the last value.")),
                    Paragraph(Text("For a shared centre the smaller of the two squared overlaps on distinct targets is bounded by half of one plus the absolute value of their dot product. The proof treats equal and opposite signs of the centre dots separately. With at most three entries, some pair must share a centre. Under the projective rotation angle twice the arccosine of the absolute overlap, the four thresholds give respectively twice the arccosine of c, the arccosine of c squared, the same angle again, and zero."))),
                DescribeRole.Theorem))));
}
