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
            Paragraph(Text("Start both routes at the same point of the round sphere. When their endpoint distances agree, choose their initial headings by a rotation about the start normal so that they end at the same point. Hold the initial tangent pointer fixed while choosing those headings. Compare its two transported readings with direct geodesic transport to that common endpoint. Equal arclength gives equal travel time when the routes follow the same positive speed law v(s) and the integral of 1/v(s) over their common arclength interval is finite. A continuous positive speed on that closed interval suffices. For the spherical spin coordinates of either route write x for the scalar component and y for the absolute vertical component. Their common radius is cos(D/2), where D is the shared endpoint distance. For a positive scalar x and a nonnegative y, the unsigned rotation relative to the direct path is E(x,y)=2 atan(y/x). The corresponding geometric expression 2 atan2(y,x) also gives the limiting angle at a zero scalar and positive y. The product formulas for those coordinates are the geometric input. The source derives them from an oriented moving frame along the great-circle legs. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7313026427")),
            Paragraph(Text("For s=(x,y) and t=(u,v), let Q mean x,u>0, y,v≥0 and x²+y²=u²+v². Set d(x,y)=x−y.")),
            Describe.Lean(
                DescribeId.Create("angle-order"), DeclarationHandle.Create(Prefix+"equal_radius_angle_order"),
                H("Ordering the spin angle on an equal-radius positive quadrant"),
                StatementSource.FromAuthor(Disp(Order())), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("If d(s)<d(t), then x<u and y>v, since a simultaneous increase or decrease of both components would change the radius. It follows that v/u<y/x. Arctangent is strictly increasing. Equality of the component differences on a common circle in this quadrant forces the two coordinate pairs to coincide, which gives the converse as well."))),
                DescribeRole.Theorem),
            Paragraph(Text("Measure all legs in half-angle radians. For the one-turn route s=(cos p cos q, sin p sin q). For the two-turn route let σ be the product of the two signed right turns. Reflection reverses both signs and preserves σ. For either sign class, take t=(cos b cos(a−σc), sin b |sin(a+σc)|). The hypothesis H requires positive a,b,c, equal half-length sums p+q=a+b+c, and p,q<π/2. Impose the equal endpoint-distance condition cos(2p)cos(2q)=cos(2a)cos(2b)cos(2c)+σ sin(2a)sin(2c). This equates the cosines of their great-circle endpoint distances. Write L=p+q. Both one-turn half-legs are positive as a consequence of matching. If p≤0, the sum L is positive and less than π/2. The one-turn endpoint cosine is then at most cos(2L). The scalar of either two-turn spin exceeds cos L, so its endpoint cosine exceeds cos(2L), a contradiction. Exchanging p and q covers q≤0. The common cosine exceeds cos(2L) by sin(2p)sin(2q)>0. The two-turn cosine formulas give the opposite weak inequality if b≥π/2, if either outer half-leg reaches π/2 for equal signs, or if a+c≥π/2 for opposite signs. Hence the two-turn spin is in the required quadrant. For every endpoint-matched pair with positive legs and common total half-length at most π/2, the strict one-turn leg bounds follow from the length. Longer endpoint-matched pairs can also satisfy them.")),
            Describe.Lean(
                DescribeId.Create("matched-spin"), DeclarationHandle.Create(Prefix+"waist_spin_strict"),
                H("Strict comparison for either signed two-turn route under H"),
                StatementSource.FromAuthor(Disp(Strict())), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Double-angle identities give twice the squared radius of each spin pair as one plus its endpoint cosine. Thus H supplies the common radius in the first theorem. For s the component difference is cos(a+b+c). For σ=+1 the increase d(t)−d(s) is 2 cos b sin a sin c. For σ=−1 it is sin b times [sin(a+c)−|sin(a−c)|]. The first expression is positive and both bounds −sin(a+c)<sin(a−c)<sin(a+c) follow from positivity of sin a cos c and cos a sin c. Both sign classes therefore have E(t)<E(s).")),
                    Paragraph(Text("For example, choose a=c=π/24 and b=π/4 with σ=+1. Then p+q=π/3 and the endpoint cosine is sin²(π/12). Along q=π/3−p the one-turn endpoint cosine varies continuously from −1/2 at p=0 to 1/4 at p=π/6. Since 0<sin²(π/12)<1/4, there is a matched positive-leg one-turn route. After aligning the endpoints, the common pointer distinguishes these equal-time routes. At the semicircle boundary, taking a=c=π/12 and b=π/3 gives two further cases. For p+q=π/2 the one-turn endpoint cosine is −cos²(2p). It ranges from −1 to 0 as p goes from 0 to π/4, reaching the two-turn values −1/8 and −5/8 at interior points. At p=π/2 the scalar of the one-turn pair vanishes. For a=c=π/3, b=atan(√3/2), q=a+b+c−π/2 and equal turns, both endpoint cosines are 11/14. The formal one-turn quotient y/x at x=0 has value zero. Its geometric rotation is π, and the two-turn rotation is 2 atan(3/4). Interchanging p and q gives the same boundary values. A second example, p=b=π/2, a=c=π/12, q=π/6 and equal turns, gives endpoint cosine −1/2 and geometric angle π for both routes. Strict geometric separation can fail at the boundary."))),
                DescribeRole.Theorem))));
}
