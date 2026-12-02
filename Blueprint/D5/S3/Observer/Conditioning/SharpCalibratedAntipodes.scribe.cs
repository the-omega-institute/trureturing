using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class SharpCalibratedAntipodesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How far apart are the two registered antipodal readings at their least separated direction?",
        H("The sharp two-setting antipodal gap"),
        Blocks(
            Paragraph(Text("Write the half-angle direction in homogeneous coordinates (u,v) and define d(u,v)=|120uv|/(225u²+289v²). The second setting uses (7u−24v,24u+7v). For a finite chart argument p=t use (1,t), and for p=∞ use (0,1). Let G(p) be the larger of the two d values. Both denominators stay positive because the input represents a direction and the second setting has determinant 625. These formulas retain the two detector settings used to distinguish the antipodal pair.")),
            Describe.Lean(DescribeId.Create("sharp-calibrated-antipodes"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/SharpCalibratedAntipodes.sharp_pair_gap"),
                H("The exact chart-wide minimum is attained"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("p"), Comma, Sp, F.Id("m"), Sp, Le, Sp, F.Id("G"), Open, F.Id("p"), Close, Sp,
                    Land, Sp, Exists, Sp, F.Id("t"), Comma, Sp, F.Id("G"), Open, F.Id("t"), Close, Sp, Eq, Sp, F.Id("m"), Comma, Sp,
                    F.Id("m"), Sp, Eq, Sp, Frac, Grp(D(1,4,0)), Grp(Seq(Sqrt, Grp(D(4,5,8,1,1,6,1))))))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The threshold m is positive. For a positive denominator b, the inequality |a|/b≥m is equivalent to 4581161a²−19600b²≥0. At a finite chart coordinate t put Q=2023t²+12336t−1575, R=2023t²−12336t−1575 and W=2880521t²+5292144t−3160521. The two cleared threshold differences factor as −400QR and 250000QW. At least one is nonnegative for every real t.")),
                    Paragraph(Text("For t≤−3 the quantities R and W are nonnegative. For −3≤t≤−1/4 one has Q≤0 and R≥0. On [−1/4,0] one has Q≤0 and W≤0. On [0,1/4] one has R≤0 and W≤0. For 1/4≤t≤2 one has Q≥0 and R≤0, and for t≥2 both Q and W are nonnegative. In the two intervals where the sign of Q varies, its sign selects the required product. At t=∞ the second setting already clears the bound. The pole of the second setting at t=7/24 also remains within the homogeneous formula.")),
                    Paragraph(Text("Take t=(−6168+3√4581161)/2023. Then Q=0, so both threshold differences vanish. Both denominators and m are positive, hence both unsigned gaps equal m. In the corresponding angular model d is the antipodal absolute label difference at one transverse prime-five setting. Passing from this antipodal minimum to a bound for all positive-length chords also uses the fixed-midpoint secant result. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7356514264 https://github.com/the-omega-institute/trureturing-books/issues/6171#issuecomment-7357440793"))),
                DescribeRole.Theorem))));
}
