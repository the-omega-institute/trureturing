using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class SixPhaseAutocorrelationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which half-turn distances remain possible after the six-phase input parity is known?",
        H("The full interval at fixed six-phase parity"),
        Blocks(
            Paragraph(Text("Draw two delays independently from a common probability law a on the six roots of unity. Their relative phase has mass c(j)=Σₖa(k)a(k+j), with indices modulo six. Let p be the even input mass minus the odd input mass, and let v be total variation between the lag law and its shift by three. Keeping only parity discards how the mass is placed within the even and odd cells.")),
            Describe.Lean(DescribeId.Create("six-phase-fixed-parity-range"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/SixPhaseAutocorrelation.fixed_parity_range"),
                H("Every distance between the parity floor and one occurs"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("R"), Open, F.Id("p"), Comma, F.Id("v"), Close, Sp, Leftrightarrow, Sp,
                    F.Id("abs"), Open, F.Id("p"), Close, Sp, Le, Sp, D(1), Sp, Land, Sp, F.Id("p"), Caret, D(2), Sp, Le, Sp, F.Id("v"), Sp, Le, Sp, D(1)))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("R(p,v) means that an actual nonnegative normalized six-cell input law has parity p and produces distance v. Set x=a(0)−a(3), y=a(4)−a(1), z=a(2)−a(5). Then p=x+y+z. The lag differences in cyclic order are E,−K,K,−E,K,−K, with E=x²+y²+z² and K=xy+yz+zx. Thus v=E+2|K|=max(p²,2E−p²), which gives the necessary lower bound. The correlation is nonnegative and sums to one, so its distance to its translated probability law is at most one.")),
                    Paragraph(Text("To realize any point of the claimed interval, write r=√v. Then |p|≤r≤1. In cyclic order choose masses ((r+p)/2,(r−p)/2,(1−r)/2,0,0,(1−r)/2). All masses are nonnegative, sum to one, and have even-minus-odd difference p. The equal masses at 2 and 5 cancel out of the three signed opposite-cell differences. Substitution gives distance r²=v. This construction also works at v=0 and p=±1. For counts (5,0,2,3,2,0), normalization gives p=1/2 and v=1/4, the lower endpoint. The adjacent equal pair has p=0 and v=1.")),
                    Paragraph(Text("In the waist model the observed line angle is doubled before taking its complex phase. A physical quarter turn then multiplies the phase by −1 and adds three to its six-bin index. Suppose that, conditional on each lag j, the entire output record has the same law K(j,·) under the two routes. The record laws are then PK and QK for the two lag laws P and Q. Summing absolute differences gives TV(PK,QK)≤TV(P,Q). This includes adaptive readings of one retained preparation when their joint conditional record law satisfies the stated common-channel assumption. A detector that additionally records the route or a route-dependent absolute phase need not satisfy it. Renewing both delays independently makes the latent lags independent. The detector records have a product law when their conditional observations are also independently renewed. The six-cell theorem itself concerns independent draws and their lag histograms. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7353814533"))),
                DescribeRole.Theorem))));
}
