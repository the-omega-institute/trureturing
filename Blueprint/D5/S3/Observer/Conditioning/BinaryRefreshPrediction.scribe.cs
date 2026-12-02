using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class BinaryRefreshPredictionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which next probabilities occur after a given bit when the stationary first two moments are fixed and inherited moments may vary?",
        H("The exact prediction interval for a retained or redrawn binary observer"),
        Blocks(
            Paragraph(Text("Let the hidden click probability x lie in [0,1]. At each transition a fresh coin retains the hidden state with probability r in [0,1], or draws it independently from a stationary law with probability 1−r. The transition coins, fresh states and emission randomness are mutually independent. Conditional on the current hidden state, the next observed bit succeeds with probability x. The stationary law has first two raw moments p=(μ,ν). Given the earlier bits, the inherited law has moments h=(α,β). Every moment pair (u,v) considered below obeys 0≤u≤1 and u²≤v≤u.")),
            Paragraph(Text("Fix the observed bit. Write e(u,v)=u and j(u,v)=v for success, and e(u,v)=1−u and j(u,v)=u−v for failure. Write e=e(p) for its stationary probability, allowing e=0. The mixed law assigns it probability Dₕ=(1−r)e+r e(h). Given Dₕ>0, its observation reweights the first moment to ((1−r)j(p)+r j(h))/Dₕ. The following transition gives next prediction Pₕ=(1−r)μ+r((1−r)j(p)+r j(h))/Dₕ. Two models may have different hidden distributions and histories. In the following comparison both use the same r, stationary moments p and observed bit.")),
            Paragraph(Text("For the exact interval put q=x when success was observed and q=1−x after failure. Let e and v be the stationary mean and second raw moment of q. Write Yₕ for the probability that the next bit agrees with the observed bit, so Yₕ=Pₕ after success and Yₕ=1−Pₕ after failure. At 0<r<1 set a=(1−r)e, b=(1−r)v, c=(√(a²+rb)−a)/r, S=a+2rc and U=a+r(b+r)/(a+r). Let H be the set of all admissible inherited moment pairs with positive event mass. Use D for the supremum of the absolute differences between two predictions from H.")),
            Describe.Lean(DescribeId.Create("prediction-diameter"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/BinaryRefreshPrediction.prediction_diameter"),
                H("A quadratic comparison and the exact attainable diameter"),
                StatementSource.FromAuthor(Disp(Seq(Begin,Grp(F.Id("aligned")),
                    Amp, F.Id("L"), Le, Sp,F.Id("P"),Underscore,F.Id("h"),Le,Sp,
                    F.Id("L"),Plus,Frac,Grp(F.Id("r"),Caret,D(2)),Grp(F.Id("M")),RowBreak,
                    Amp, Lvert, Sp, F.Id("P"),Underscore,F.Id("h"),Minus,F.Id("P"),Underscore,F.Id("k"), Rvert,
                    Le, Sp, Frac,Grp(F.Id("r"),Caret,D(2)),Grp(F.Id("M")),
                    Comma, Sp, F.Id("e"),Gt,D(0),Rightarrow,Sp,Frac,Grp(F.Id("r"),Caret,D(2)),Grp(F.Id("M")),Le,Frac,Grp(F.Id("r"),Caret,D(2)),Grp(F.Id("e")),
                    RowBreak, Amp, D(0),Lt,F.Id("r"),Lt,D(1),Comma,Sp,F.Id("e"),Gt,D(0),Rightarrow,Sp,
                    F.Id("Y"),Open,F.Id("H"),Close,Eq, OpenBracket,F.Id("S"),Comma,F.Id("U"),CloseBracket,Comma,Quad,Sp,
                    F.Id("D"),Eq,F.Id("U"),Minus,F.Id("S"),Lt,Frac,Grp(F.Id("r"),Caret,D(2)),Grp(F.Id("M")),
                    RowBreak, Amp, F.Id("r"),Gt,D(0),Comma,Sp,F.Id("e"),Eq,D(0),Rightarrow,Sp,F.Id("Y"),Open,F.Id("H"),Close,Eq,Open,D(0),Comma,F.Id("r"),CloseBracket,
                    RowBreak, Amp, F.Id("r"),Eq,D(0),Rightarrow,Sp,F.Id("P"),Underscore,F.Id("h"),Eq,Mu,Comma,Quad,Sp,
                    F.Id("r"),Eq,D(1),Rightarrow,Sp,F.Id("Y"),Open,F.Id("H"),Close,Eq,Open,D(0),Comma,D(1),CloseBracket,
                    End,Grp(F.Id("aligned"))))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Here M=(1−r)e+r is the maximum possible mixed bit mass, and L=(1−r)μ+r(1−r)j(p)/M. The first line applies to every admissible h with Dₕ>0. The second holds for all admissible h,k with both mixed masses positive. Admissibility gives 0≤j(h)≤e(h)≤1. Thus the success-weighted numerator of the conditional mean is at least (1−r)j(p), and its complementary numerator is at least (1−r)(e−j(p)). Each actual denominator is at most M. Dividing both nonnegative lower bounds by M produces an interval for the conditional mean of width r/M. The following retention multiplies that width by r. When e>0, M≥e gives the further bound r²/e. For μ strictly between zero and one, r²/min(μ,1−μ) bounds both bits at once.")),
                    Paragraph(Text("For interior retention and e>0 the complete interval in the third line is attained as inherited moments range over H. To see this, write z,w for the inherited first two moments of q. The posterior mean of q is Q=(b+rw)/(a+rz). The exact-image theorem gives Q in [2c,(b+r)/(a+r)] and every point of that interval is attained by a deterministic inherited q. The extra transition sends Q to a+rQ. Taking the two endpoints attains the stated diameter in either bit orientation. The strict saving follows from b>0 and c=b/(√(a²+rb)+a): the square root is smaller than a+r, so 2c>b/(a+r). A model restricted to its actually reachable histories may realize a smaller set. At e=0 stationary admissibility forces v=0. For any r>0, conditioning on the inherited event gives z>0 and Y=r w/z. All and only values in (0,r] occur: deterministic inherited q=y/r realizes each requested y. At r=1 for every stationary law, positive likelihood gives z>0, hence w/z lies in (0,1], and every such y is realized by deterministic q=y. At r=0 every algebraic success prediction equals μ for arbitrary inherited moments. At e=0 and r=0 the conditioning event has zero mass. The motivating binary experiment and its finite-state replay are given in the source. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7338553370"))),
                DescribeRole.Theorem))));
}
