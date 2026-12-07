using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class SingleAxisPhaseInversionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed scalar detector has an unknown offset and an unknown planar axis. Which five readings can come from a rotation, and when do they determine it?",
        H("Inverting five readings from one scalar detector"),
        Blocks(Describe.Lean(DescribeId.Create("five-exposure-inverse"),
            DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/SingleAxisPhaseInversion.five_exposure_inverse"),
            H("Realizability and uniqueness with an unknown affine detector"),
            StatementSource.FromAuthor(Disp(Seq(Begin, Grp(F.Id("aligned")),
                Amp, F.Id("c"), Eq, Frac, Grp(F.Id("r"), Underscore, Grp(Plus), Plus, F.Id("r"), Underscore, Grp(Minus)), Grp(D(2)), Comma, Quad, Sp,
                F.Id("a"), Eq, Frac, Grp(F.Id("r"), Underscore, Grp(Plus), Minus, F.Id("r"), Underscore, Grp(Minus)), Grp(D(2)), Comma, Quad, Sp,
                F.Id("b"), Eq, F.Id("r"), Underscore, Grp(F.Id("J")), Minus, F.Id("c"), Comma, RowBreak,
                Amp, F.Id("u"), Eq, F.Id("y"), Minus, F.Id("c"), Comma, Quad, Sp, F.Id("v"), Eq, F.Id("z"), Minus, F.Id("c"), Comma, Quad, Sp,
                F.Id("G"), Eq, F.Id("a"), Caret, D(2), Plus, F.Id("b"), Caret, D(2), Comma, Quad, Sp,
                F.Id("H"), Eq, F.Id("u"), Caret, D(2), Plus, F.Id("v"), Caret, D(2), Comma, RowBreak,
                Amp, F.Id("q"), Eq, Open, F.Id("C"), Comma, F.Id("S"), Close, Comma, Quad, Sp,
                F.Id("C"), Caret, D(2), Plus, F.Id("S"), Caret, D(2), Eq, D(1), Comma, RowBreak,
                Amp, Exists, Sp, F.Id("q"), Sp, Operatorname, Grp(F.Id("Fits")), Open, F.Id("q"), Close, Sp,
                Leftrightarrow, Sp, F.Id("H"), Eq, F.Id("G"), Comma, RowBreak,
                Amp, Exists, Bang, Sp, F.Id("q"), Sp, Operatorname, Grp(F.Id("Fits")), Open, F.Id("q"), Close, Sp,
                Leftrightarrow, Sp, F.Id("G"), Neq, D(0), Sp, Land, Sp, F.Id("H"), Eq, F.Id("G"), Comma, RowBreak,
                Amp, Forall, Sp, F.Id("q"), Sp, Operatorname, Grp(F.Id("Fits")), Open, F.Id("q"), Close, Sp,
                Leftrightarrow, Sp, F.Id("G"), Eq, F.Id("H"), Eq, D(0), Comma, RowBreak,
                Amp, F.Id("G"), Neq, D(0), Sp, Rightarrow, Sp, Open,
                Operatorname, Grp(F.Id("Fits")), Open, F.Id("q"), Close, Sp, Leftrightarrow, Sp, F.Id("q"), Eq,
                Open, Frac, Grp(F.Id("au"), Plus, F.Id("bv")), Grp(F.Id("G")), Comma, Frac, Grp(F.Id("bu"), Minus, F.Id("av")), Grp(F.Id("G")), Close, Close,
                End, Grp(F.Id("aligned"))))),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text("The five readings are arbitrary real numbers (r₊,r₋,rⱼ,y,z). Expose a detector d(x₁,x₂)=c+a x₁+b x₂ to three reference directions w,−w,Jw, and then expose the same detector to the transported w,Jw. A candidate oriented rotation q=(C,S), where C²+S²=1, fits if some detector produces all five readings. The reference readings uniquely force c=(r₊+r₋)/2, a=(r₊−r₋)/2 and b=rⱼ−c. Let u=y−c and v=z−c in the displayed classification.")),
                Paragraph(Text("The two centered terminal readings must satisfy u=aC+bS and v=bC−aS. Squaring and adding gives H=G. When G≠0 the coefficient matrix squares to G times the identity, so the displayed inverse is necessary and sufficient for any candidate q. Its squared length is H/G. Consequently consistent data give a unique oriented rotation, including the half turn (−1,0).")),
                Paragraph(Text("When G=0 both detector coefficients vanish. Consistency then requires u=v=0, and every orientation fits. Conversely if every orientation fits, compare the identity and the half turn. Their opposite centered predictions force both coefficients to vanish. Inconsistent radii admit no rotation.")),
                Paragraph(Text("The linked book experiment supplies the five-exposure design, a separate four-exposure lower-bound argument, an error estimate, and rational examples. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7335365391"))),
            DescribeRole.Theorem))));
}
