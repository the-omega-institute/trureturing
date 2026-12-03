using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class TwoFrameAngleDesignDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At which relative angle do two freely adjustable throat frames best distinguish diameters?",
        H("A unique optimal angle for two throat frames"),
        Blocks(
            Paragraph(Text("At doubled endpoint angle q the raw difference between antipodal labelled outputs of one frame is h(q)=60|sin q|/(257−32 cos q). A second frame at physical offset d/2 reports h(q+d). Write R(d,q) for the larger value, with d in [0,π] and q in [−π,π]. These intervals reduce the physical displacement by symmetry and cover one full period of the measured state. Let C be the positive root of 514C²+32C−257=0, b=arccos C, and m=h(π−b). Write P=π. Let U(d) mean that R(d,q)≥m throughout the stated q interval.")),
            Describe.Lean(DescribeId.Create("two-frame-angle-design"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/TwoFrameAngleDesign.unique_frame_threshold"),
                H("The optimal antipodal floor determines the free frame displacement"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("d"), Comma, Sp, Open, D(0), Sp, Le, Sp, F.Id("d"), Sp, Le, Sp, F.Id("P"), Close, Sp, Implies, Sp, Open, F.Id("U"), Open, F.Id("d"), Close, Sp,
                    Iff, Sp, F.Id("d"), Eq, D(2), F.Id("b"), Close, Sp, Land, Sp,
                    F.Id("R"), Open, D(2), F.Id("b"), Comma, F.Id("P"), Minus, F.Id("b"), Close, Eq, F.Id("m")))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The quadratic root gives π/4<b<π/3. Put a=π−3b, so 0<a<b. On [0,π], h reaches or exceeds m exactly on [a,π−b]. For X=cos q, squaring the nonnegative numerator comparison and clearing positive denominators gives (X+C)(cos a−X)K, where K=(257+32C)²+1024(1−C²)>0. The identity uses cos a=−4C³+3C and the quadratic equation for C. Cosine decreases on [0,π], giving the claimed interval.")),
                    Paragraph(Text("Reflect and translate the strict sublevel around the circle. Its two components have radii a about 0 and b about π. For d=2b these arcs and the two translated arcs have disjoint interiors, since the separations are d=2b and π−d=a+b. The point q=π−b puts both measurements on the threshold. For d<2b, choose q=π−d/2 inside the larger arc of each frame. For d>2b, choose q=a(π−d)/(a+b), which places q near zero and q+d near π, strictly inside both sublevel sets. Hence every other reduced displacement has an explicit violating state.")),
                    Paragraph(Text("In unit-circle endpoint coordinates (X,Y)=(cos θ,sin θ), the two offset-subtracted port labels are 15|Y|/(34+16X) and 15|Y|/(34−16X). Their values exchange at the opposite endpoint. The absolute change of either label is 480|XY|/(1156−256X²), which becomes h(2θ) by the double-angle identities. Rotating this endpoint frame by β changes q=2θ by d=2β. Thus b is the angle between frames on the endpoint circle. If the endpoint circle itself parametrizes doubled physical line directions, those line angles differ by b/2.")),
                    Paragraph(Text("The free endpoint-frame angle b is approximately 47.416558°. The sharp raw difference is approximately 0.15853956. In the four-output circle model a diameter has length two, so its divided difference is half that raw value. For a chord with fixed angular midpoint, choose the shorter arc and write its half-angle as η with 0<η≤π/2. Its length is 2 sin η. The separate LabelledThroatAntipodes.same_midpoint_minimum theorem bounds the normalized discrepancy for the two labels below by that at η=π/2 in the same midpoint frame. Apply it to each of the two rotated frames, take their maximum, and use the attaining diameter to obtain the four-label sharp bound m/2. https://github.com/the-omega-institute/trureturing/issues/38654#issuecomment-7358745474"))),
                DescribeRole.Theorem))));
}
