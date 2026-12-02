using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProjectionRange;

internal sealed class ProjectionToleranceEnvelopeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two unit pointers in real three-space have initial projection shares differing by at most e. How far apart can their shares on a second memory line be?",
        H("The maximum separation at a given initial tolerance"),
        Blocks(Describe.Lean(DescribeId.Create("tolerance-envelope"),
            DeclarationHandle.Create("D5/S3/Geometry/ProjectionRange/ProjectionToleranceEnvelope.tolerance_envelope"),
            H("The sharp tolerance envelope for two line projections"),
            StatementSource.FromAuthor(Disp(Seq(
                Begin, Grp(F.Id("aligned")),
                Amp, D(0), Leq, Sp, F.Id("e"), Leq, D(1), Comma, Quad, Sp, F.Id("k"), Eq, Operatorname, Grp(F.Id("cos")), Open, D(2), Beta, Close,
                Comma, Quad, Sp, F.Id("l"), Eq, Sin, Open, D(2), Beta, Close, Comma, RowBreak,
                Amp, F.Id("M"), Eq, Max, Underscore, Grp(
                    Vert, Sp, F.Id("x"), Vert, Eq, Vert, Sp, F.Id("y"), Vert, Eq, D(1), Comma,
                    Lvert, Sp, F.Id("P"), Open, F.Id("x"), Close, Minus, F.Id("P"), Open, F.Id("y"), Close, Rvert, Leq, Sp, F.Id("e")),
                Sp, Lvert, Sp, F.Id("Q"), Open, F.Id("x"), Close, Minus, F.Id("Q"), Open, F.Id("y"), Close, Rvert, Comma, RowBreak,
                Amp, F.Id("M"), Eq, F.Id("e"), F.Id("k"), Plus, Sqrt, Grp(D(1), Minus, F.Id("e"), Caret, Grp(D(2))), F.Id("l"),
                Quad, Open, F.Id("e"), Lt, F.Id("k"), Close, Comma, RowBreak,
                Amp, F.Id("M"), Eq, D(1), Quad, Leftrightarrow, Quad, Sp, F.Id("k"), Leq, Sp, F.Id("e"),
                End, Grp(F.Id("aligned"))))),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text("Take unit normals (1,0,0) and (c,s,0) to specify the two measured directions, where c=cos β and s=sin β are nonnegative. For unit pointers x,y the functions P and Q are their respective initial and final shares. The measurements are squared norms of orthogonal projections onto their spans. M is the attained maximum of the absolute final discrepancy over all pairs with true initial discrepancy at most e. The tilt β ranges from zero to π/2, including coincident and orthogonal memory lines.")),
                Paragraph(Text("For e<k put h=√(1−e²) and L=kh−le. Then h>0 and L≥0. Subtract L times the initial share from h times the final share. On the coordinate plane the resulting form has endpoints (h−L±l)/2. They enclose zero, the value in the third direction, because l²−(h−L)²=4hLs². The coordinate proof bounds the planar term using (x₀²−x₁²)²+(2x₀x₁)²=(x₀²+x₁²)². The full spread is at most l. Restoring the initial term gives the final bound (Le+l)/h=ek+hl.")),
                Paragraph(Text("For e<k choose (a,b,0) and (−b,a,0), where a=√((1+e)/2) and b=√((1−e)/2). Their initial signed difference is e and their final signed difference is ek+hl. This is strictly below one because (e,h) and (k,l) are unequal unit vectors. For 0≤k≤e the two pointers (c,s,0) and (−s,c,0) attain one with initial discrepancy k. For k<0 the equal-initial-share theorem supplies a pair with final shares one and zero. Thus the smallest admissible tolerance giving full separation is max(0,k).")),
                Paragraph(Text("The linked book comment gives a measurement-error application of the theorem and its exact rational check. If two reported initial shares agree and each has error at most δ, their true difference is at most e=min(1,2δ). Conversely any pair within this difference admits its midpoint as a common report. For c=12/13, s=5/13 and δ=7/50, the inputs are e=7/25 and h=24/25. Since k=119/169 and l=120/169, the theorem gives the worst-case final gap (7·119+24·120)/(25·169)=3713/4225. The formal theorem takes true initial share tolerance as its input. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7333112356"))),
            DescribeRole.Theorem))));
}
