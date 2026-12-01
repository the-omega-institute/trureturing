using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.WrappedGyroscope;

internal sealed class WaistSpinGapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/WrappedGyroscope/WaistSpinGap.";
    private static Formula V(string x) => F.Id(x);
    private static Formula Angle(Formula s) => Call("E",s);
    private static Formula Difference(Formula s) => Call("d",s);
    private static Formula Order() => Seq(V("Q"), Sp, Rightarrow, Sp, Open, Angle(V("t")), Sp, Lt, Sp, Angle(V("s")),
        Sp, Iff, Sp, Difference(V("s")), Sp, Lt, Sp, Difference(V("t")), Close);
    private static Formula Strict() => Seq(V("H"), Sp, Rightarrow, Sp,
        Angle(V("t")), Sp, Lt, Sp, Angle(V("s")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How does one common tangent pointer separate the two clock-matched routes on a round waist?",
        H("A common pointer distinguishes matched one-turn and two-turn routes"),
        Blocks(
            Paragraph(Text("Prepare the same unit tangent vector on both routes and compare the endpoint readings with parallel transport on the direct geodesic. For the spherical spin coordinates of either route write x for the scalar component and y for the absolute vertical component. Their common radius is cos(D/2), where D is the shared endpoint distance. The unsigned rotation relative to the direct path is E(x,y)=2 atan(y/x). The product formulas for those coordinates are the geometric input. The source derives them from an oriented moving frame along the great-circle legs. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7313026427")),
            Paragraph(Text("For s=(x,y) and t=(u,v), let Q mean x,u>0, y,v≥0 and x²+y²=u²+v². Set d(x,y)=x−y.")),
            Describe.Lean(
                DescribeId.Create("angle-order"), DeclarationHandle.Create(Prefix+"equal_radius_angle_order"),
                H("Ordering the spin angle on an equal-radius positive quadrant"),
                StatementSource.FromAuthor(Disp(Order())), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("If d(s)<d(t), then x<u and y>v, since a simultaneous increase or decrease of both components would change the radius. It follows that v/u<y/x. Arctangent is strictly increasing. Equality of the component differences on a common circle in this quadrant forces the two coordinate pairs to coincide, which gives the converse as well."))),
                DescribeRole.Theorem),
            Paragraph(Text("Measure all legs in half-angle radians. For the one-turn route s=(cos p cos q, sin p sin q). For the two-turn route write σ=+1 or −1, and take t=(cos b cos(a−σc), sin b |sin(a+σc)|). The hypothesis H requires positive a,b,c,p,q, length p+q=a+b+c<π/2, and the common endpoint condition cos(2p)cos(2q)=cos(2a)cos(2b)cos(2c)+σ sin(2a)sin(2c). The latter equates the cosine of the great-circle endpoint distance in the two constructions.")),
            Describe.Lean(
                DescribeId.Create("matched-spin"), DeclarationHandle.Create(Prefix+"waist_spin_strict"),
                H("Strict comparison for either signed two-turn route under H"),
                StatementSource.FromAuthor(Disp(Strict())), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Double-angle identities give twice the squared radius of each spin pair as one plus its endpoint cosine. Thus H supplies the common radius in the first theorem. For s the component difference is cos(a+b+c). For σ=+1 the increase d(t)−d(s) is 2 cos b sin a sin c. For σ=−1 it is sin b times [sin(a+c)−|sin(a−c)|]. The first expression is positive and both bounds −sin(a+c)<sin(a−c)<sin(a+c) follow from positivity of sin a cos c and cos a sin c. Both mirrors therefore have E(t)<E(s).")),
                    Paragraph(Text("For example, choose a=c=π/24 and b=π/4 with σ=+1. Then p+q=π/3 and the endpoint cosine is sin²(π/12). Along q=π/3−p the one-turn endpoint cosine varies continuously from −1/2 at p=0 to 1/4 at p=π/6. Since 0<sin²(π/12)<1/4, there is a matched positive-leg one-turn route. Observing the common pointer at the shared endpoint distinguishes those routes even when their total travel times agree."))),
                DescribeRole.Theorem))));
}
