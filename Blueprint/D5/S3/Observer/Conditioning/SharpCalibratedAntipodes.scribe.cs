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
            Paragraph(Text("Let θ be the physical line angle. The endpoint directions of the two orthogonal physical lines are θ and θ+π/2. Their doubled vectors v and −v are antipodal. The rational chart represents u=4θ, so its finite parameter is t=tan(u/2)=tan(2θ). Exchanging the two lines adds 2π to u and preserves t. For homogeneous chart coordinates (U,V) set d(U,V)=|120UV|/(225U²+289V²). At finite t use (1,t) and at infinity use (0,1). The second setting maps (U,V) to (7U−24V,24U+7V). Let G(p) be the larger response and m=140/√4581161. Write L=(−6168−3√4581161)/2023 and H=(−6168+3√4581161)/2023 for the two finite projective points.")),
            Describe.Lean(DescribeId.Create("sharp-calibrated-antipodes"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/SharpCalibratedAntipodes.sharp_pair_gap"),
                H("The two minimizing directions on the projective chart"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("p"), Comma, Sp, F.Id("m"), Sp, Le, Sp, F.Id("G"), Open, F.Id("p"), Close, Sp, Land, Sp,
                    Open, F.Id("G"), Open, F.Id("p"), Close, Sp, Eq, Sp, F.Id("m"), Sp, Iff, Sp,
                    Open, F.Id("p"), Sp, Eq, Sp, F.Id("L"), Sp, Lor, Sp, F.Id("p"), Sp, Eq, Sp, F.Id("H"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The threshold m is positive. For a positive denominator b, the inequality |a|/b≥m is equivalent to 4581161a²−19600b²≥0. At a finite chart coordinate t put Q=2023t²+12336t−1575, R=2023t²−12336t−1575 and W=2880521t²+5292144t−3160521. The two cleared threshold differences factor as −400QR and 250000QW. At least one is nonnegative for every real t.")),
                    Paragraph(Text("For t≤−3 the quantities R and W are nonnegative. For −3≤t≤−1/4 one has Q≤0 and R≥0. On [−1/4,0] one has Q≤0 and W≤0. On [0,1/4] one has R≤0 and W≤0. For 1/4≤t≤2 one has Q≥0 and R≤0, and for t≥2 both Q and W are nonnegative. In the two intervals where the sign of Q varies, its sign selects the required product. At t=∞ the second setting already clears the bound. The pole of the second setting at t=7/24 also remains within the homogeneous formula.")),
                    Paragraph(Text("If Q vanishes, both threshold differences vanish, giving G=m. If Q is nonzero, the sign estimates in the applicable interval give a strictly positive threshold difference for at least one setting. The two real roots of Q are L and H. At infinity the second response equals 20160/143761, strictly greater than m.")),
                    Paragraph(Text("In the stated physical calibration set y=cos θ, z=sin θ and c=−3/5. The pre-rotated transverse readouts for the orthogonal lines are 1/2+|cyz|/(y²+c²z²) and 1/2+|cyz|/(z²+c²y²). Their absolute difference simplifies to 60|sin(4θ)|/(257−32cos(4θ)); substitution of the half-angle parameter gives d(1,t). A pre-rotation by α with cos α=−3/5 and sin α=4/5 gives tan(2α)=24/7. The tangent addition formula gives the homogeneous second setting, including its pole. The all-chord application has a further geometric premise. For a doubled direction v=(X,Y) on the unit circle put P(X,Y)=15|Y|/(34+16X) and let R be the doubled-direction rotation through 2α. The full four-coordinate readout with its common offset removed is F(v)=(P(v),P(−v),P(Rv),P(−Rv)). Each chord compares the same four labels at both endpoints. The frozen LabelledThroatAntipodes.same_midpoint_minimum result applies to the pair P(v),P(−v) and separately to the pair P(Rv),P(−Rv) on that chord. Taking the maximum bounds the normalized discrepancy ‖F(v)−F(w)‖∞/|v−w| from below by half the corresponding antipodal gap. The chord of an antipodal pair has length two, so combining that result with this chart minimum gives the sharp inverse factor 2/m. The registered theorem establishes the chart minimum and its two minimizing points. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7356514264 https://github.com/the-omega-institute/trureturing-books/issues/6171#issuecomment-7357440793"))),
                DescribeRole.Theorem))));
}
