using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.WrappedGyroscope;

internal sealed class CayleySharedLegGapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/WrappedGyroscope/CayleySharedLegGap.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can a shared spherical leg preserve the endpoint when the two routes turn different numbers of times?",
        H("Shared legs in rational Cayley coordinates"),
        Blocks(
            Paragraph(Text("A two-turn spherical route has legs A,B,C and two signed right turns whose turn signs have product σ. Its endpoint-distance cosine is T=cos A cos B cos C+σ sin A sin C. A one-turn route of the same length sharing the first outer leg has endpoint cosine U=cos A cos(B+C). Sharing the middle leg gives V=cos B cos(A+C). Reversing the three-leg order covers the other outer leg, and exchanging the one-turn legs preserves its endpoint cosine. The source geometry takes strictly positive legs with total length below π/2. Its endpoint cosine formulas supply the geometric input to the rational identities. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7320222280")),
            Paragraph(Text("Write a=tan(A/2), b=tan(B/2), c=tan(C/2). For a rational setting x, write C(x)=(1−x²)/(1+x²) and S(x)=2x/(1+x²). The algebraic criterion assumes 0<a≤1, b>0 and c≠0. Thus A may reach a right angle, B can extend up to π, and c may have either sign. Define F=−S(c)[C(a)S(b)+σS(a)] and G=−[C(b)+σ]S(a)S(c). Write M for U=T, J for σ=−1 and S(a)=C(a)S(b) together, and W for the existence of a positive rational right triangle of area one.")),
            Describe.Lean(
                DescribeId.Create("shared-leg"), DeclarationHandle.Create(Prefix+"shared_leg_criterion"),
                H("Exact endpoint gaps and the rational area-one obstruction"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("U"),Sp,Minus,Sp,F.Id("T"),Sp,Eq,Sp,F.Id("F"),Sp,Land,Sp,F.Id("V"),Sp,Minus,Sp,F.Id("T"),Sp,Eq,Sp,F.Id("G"),Sp,Land,Sp,F.Id("V"),Sp,Neq,Sp,F.Id("T"),Sp,Land,Sp,Open,F.Id("M"),Sp,Iff,Sp,F.Id("J"),Close,Sp,Land,Sp,Open,F.Id("M"),Sp,Rightarrow,Sp,F.Id("W"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The endpoint differences are U−T=F and V−T=G. The middle difference is nonzero because −1<C(b)<1 and neither sine factor vanishes. The outer endpoint-distance cosines agree precisely when σ=−1 and S(a)=C(a)S(b). Indeed the gap vanishes when its bracket vanishes, and C(a)≥0 and S(a),S(b)>0. An outer match then forces C(a)>0. Equal endpoint-distance cosines permit a rotation of the starting azimuth to align the endpoints.")),
                    Paragraph(Text("In such a match take t=S(b), X=1/C(a), Y=|C(b)|. The circle identities give X²=1+t² and Y²=1−t², so X>Y≥0. The positive rational legs (X+Y)/t and (X−Y)/t with hypotenuse 2/t satisfy Pythagoras and have area one. The Lean statement proves existence of this triangle from a match. Fermat’s right-triangle theorem excludes a rational right triangle of area one and gives the numerical obstruction in the source. This last number-theoretic implication is external to the registered declarations. https://kconrad.math.uconn.edu/blurbs/ugradnumthy/congnumber.pdf"))), DescribeRole.Theorem),
            Paragraph(Text("For the following identity take any rational p, set a=b=c=p⁻¹ and take opposite turn signs, σ=−1. The inverse at p=0 is zero in ℚ. Let g(q) denote this opposite-sign equal-setting gap at 1/q. Write B for the uniform estimate 8/(q²+1)≤8−q⁴g(q)≤24/(p²+1) whenever q²≥p².")),
            Describe.Lean(
                DescribeId.Create("equal-setting"), DeclarationHandle.Create(Prefix+"equal_setting_gap"),
                H("The opposite-sign error at a common setting"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("U"),Sp,Minus,Sp,F.Id("T"),Sp,Eq,Sp,new Formula.Fraction(Seq(Num(8),new Formula.Power(F.Id("p"),Num(2))),new Formula.Power(Seq(Open,new Formula.Power(F.Id("p"),Num(2)),Sp,Plus,Sp,Num(1),Close),Num(3))),Sp,Land,Sp,F.Id("B")))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("At a=b=c=1/p and σ=−1 the gap is S(1/p)²[1−C(1/p)], which simplifies to the displayed fraction. The rational identity also includes p=0 under totalized inversion. In the source geometry an integer p≥4 gives positive legs and total length below π/2. For p=5 the cosine gap is 25/2197. For s=q²/(1+q²) the scaled deficit is 8(1+s+s²)/(1+q²). Since 0≤s≤1 this proves B, including both signs and zero. Thus q⁴g(q) approaches 8 as |q| grows, uniformly on each indicated tail."))), DescribeRole.Theorem))));
}
