using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class BinaryRefreshPredictionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How far apart can two next-click probabilities be after a common observed bit when the two stationary click laws agree on their first two moments?",
        H("A common prediction interval for a retained or redrawn binary observer"),
        Blocks(
            Paragraph(Text("Let the hidden click probability x lie in [0,1]. At each transition a fresh coin retains the hidden state with probability r in [0,1], or draws it independently from a stationary law with probability 1−r. The transition coins, fresh states and emission randomness are mutually independent. Conditional on the current hidden state, the next observed bit succeeds with probability x. The stationary law has first two raw moments p=(μ,ν). Given the earlier bits, the inherited law has moments h=(α,β). Every moment pair (u,v) considered below obeys 0≤u≤1 and u²≤v≤u.")),
            Paragraph(Text("Fix the observed bit. Write e(u,v)=u and j(u,v)=v for success, and e(u,v)=1−u and j(u,v)=u−v for failure. Its stationary probability e=e(p) is positive. The mixed law assigns it probability Dₕ=(1−r)e+r e(h). Given Dₕ>0, its observation reweights the first moment to ((1−r)j(p)+r j(h))/Dₕ. The following transition gives next prediction Pₕ=(1−r)μ+r((1−r)j(p)+r j(h))/Dₕ. Two models may have different hidden distributions and histories. In the following comparison both use the same r, stationary moments p and observed bit.")),
            Describe.Lean(DescribeId.Create("prediction-diameter"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/BinaryRefreshPrediction.prediction_diameter"),
                H("Quadratic diameter after conditioning on one bit"),
                StatementSource.FromAuthor(Disp(Seq(Begin,Grp(F.Id("aligned")),
                    Amp, F.Id("L"), Le, Sp,F.Id("P"),Underscore,F.Id("h"),Le,Sp,
                    F.Id("L"),Plus,Frac,Grp(F.Id("r"),Caret,D(2)),Grp(F.Id("M")),RowBreak,
                    Amp, Lvert, Sp, F.Id("P"),Underscore,F.Id("h"),Minus,F.Id("P"),Underscore,F.Id("k"), Rvert,
                    Le, Sp, Frac,Grp(F.Id("r"),Caret,D(2)),Grp(F.Id("M")),
                    Le, Sp, Frac,Grp(F.Id("r"),Caret,D(2)),Grp(F.Id("e")),
                    End,Grp(F.Id("aligned"))))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Here M=(1−r)e+r is the maximum possible mixed bit mass, and L=(1−r)μ+r(1−r)j(p)/M. The first line applies to every admissible h with Dₕ>0. The second holds for all admissible h,k with both mixed masses positive. Admissibility gives 0≤j(h)≤e(h)≤1. Thus the success-weighted numerator of the conditional mean is at least (1−r)j(p), and its complementary numerator is at least (1−r)(e−j(p)). Each actual denominator is at most M. Dividing both nonnegative lower bounds by M produces an interval for the conditional mean of width r/M. The following retention multiplies that width by r. Since M≥e, the displayed diameter is at most r²/e. For μ strictly between zero and one, r²/min(μ,1−μ) bounds both bits at once.")),
                    Paragraph(Text("At r=0 the next prediction equals μ. At r=1 the positive-mass condition restricts which histories can be compared. Two stationary laws with matching first two moments can still have different third moments, and two successive successes can then yield distinct predictions for every positive r. The source supplies a pair of retain-or-redraw models and an independent filtering calculation. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7338553370"))),
                DescribeRole.Theorem))));
}
