using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class FourLabelledThroatInverseDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much can the four labelled circular readings attenuate a change of direction?",
        H("The sharp inverse bound for four labelled throat readings"),
        Blocks(
            Paragraph(Text("For a unit midpoint p=(c,y) and a half-angle pair (x,s) with x²+s²=1, x≥0 and s>0, the two endpoints have coordinates (cx∓ys,yx±cs) and chord length 2s. In the first frame each endpoint (a,b) reports 15|b|/(34+16a) and 15|b|/(34−16a). The second frame measures the same two labels using midpoint ((−7c+24y)/25,(−24c−7y)/25). Write C(z) for the largest of the four absolute like-label differences divided by 2s, where z=(p,(x,s)). Write H(z) for the preceding domain constraints, U(p) for the unit midpoint condition, and A(p)=C(p,(0,1)) for the antipodal value.")),
            Describe.Lean(DescribeId.Create("four-labelled-throat-inverse"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/FourLabelledThroatInverse.sharp_four_output_floor"),
                H("The all-chord lower bound is attained by antipodal endpoints"),
                StatementSource.FromAuthor(Disp(Seq(
                    Open, Forall, Sp, F.Id("z"), Comma, Sp, F.Id("H"), Open, F.Id("z"), Close, Sp, Implies, Sp,
                    F.Id("m"), Sp, Le, Sp, F.Id("C"), Open, F.Id("z"), Close, Close, Sp, Land, Sp,
                    Open, Exists, Sp, F.Id("p"), Comma, Sp, F.Id("U"), Open, F.Id("p"), Close, Sp, Land, Sp,
                    F.Id("A"), Open, F.Id("p"), Close, Sp, Eq, Sp, F.Id("m"), Close, Comma, Sp,
                    F.Id("m"), Sp, Eq, Sp, Frac, Grp(D(7,0)), Grp(Seq(Sqrt, Grp(D(4,5,8,1,1,6,1))))))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The fixed-midpoint secant theorem applies to each frame because the second frame preserves c²+y². At any admissible half-angle each frame bounds its own antipodal secant from below, and the maximum of those two inequalities compares all four endpoint readings. A diameter has length two. Twice the first frame's antipodal secant is d(y,−c), where d(u,v)=|120uv|/(225u²+289v²). Twice the second is d(7u−24v,24u+7v) at (u,v)=(y,−c). Its homogeneous coordinates carry the common scale −1/25, which cancels from d.")),
                    Paragraph(Text("When y is nonzero, divide (y,−c) by y and use the finite projective chart t=−c/y. When y vanishes the same unit midpoint yields the infinite chart point. The sharp projective bound for the larger d value is 140/√4581161 throughout both cases. A finite equality coordinate t gives the real unit midpoint (−t,1)/√(1+t²), where the half-angle pair (0,1) realizes an actual diameter and both divisions by two agree.")),
                    Paragraph(Text("Consequently the endpoint chord distance is at most √4581161/70 times the maximum absolute difference between corresponding outputs. The exhibited diameter forces that reciprocal to be the smallest such coefficient for this detector and these two metrics. The calculation uses circular geometry and the specified fixed frames. https://github.com/the-omega-institute/trureturing-books/issues/6171#issuecomment-7357440793"))),
                DescribeRole.Theorem))));
}
