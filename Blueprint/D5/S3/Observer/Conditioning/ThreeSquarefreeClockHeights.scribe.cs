using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class ThreeSquarefreeClockHeightsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can two separately calibrated clocks at different heights agree at three squarefree addresses?",
        H("Three squarefree reports determine the clock height"),
        Blocks(
            Paragraph(Text("A support A is a finite set of distinct primes, with address n(A) equal to their product. The empty support has address 1. A clock consists of a real origin τ, a real height γ and an arbitrary integer-valued marking m(A). Its report at A is the unit complex number exp(i(τ+2γ log n(A)+πm(A))). A fit f consists of two such clocks and three supports A,B,C. Let D(f) say that the supports are pairwise distinct, M(f) that the sum of the three pairwise chord distances between the actual reports vanishes, equivalently that all three pairs agree, and g and h denote the two fitted heights.")),
            Describe.Lean(DescribeId.Create("three-squarefree-clock-heights"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/ThreeSquarefreeClockHeights.three_reports_force_height"),
                H("Three exact marked observations force equal heights"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("f"), Comma, Sp, F.Id("D"), Open, F.Id("f"), Close, Sp, Land, Sp,
                    F.Id("M"), Open, F.Id("f"), Close, Sp, Implies, Sp, F.Id("g"), Sp, Eq, Sp, F.Id("h")))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Let H=2(γ₁−γ₂), and abbreviate log n(A), log n(B), log n(C) by a,b,c. At each matched address the difference of the two unmarked phases is an integer multiple of π. Subtract the relation at A from those at B and C. The common origin difference drops out, leaving H(b−a)=jπ and H(c−a)=kπ for integers j,k. If H is nonzero, eliminating π gives k(b−a)=j(c−a).")),
                    Paragraph(Text("Expand the three logarithms into sums of prime logarithms over A∪B∪C. Integer independence of prime logarithms makes k(1_B−1_A)=j(1_C−1_A) at every prime. At a coordinate where A and B differ, the C coordinate agrees with either A or B, so k is zero or equals j. If k is zero then A≠C forces j=0. If k=j is nonzero, the equality at every coordinate would give B=C. Thus j=k=0. Applying the same independence argument to coefficients (1,0) rules out b=a. The equation H(b−a)=0 contradicts a nonzero height difference.")),
                    Paragraph(Text("For two distinct addresses alone, set both clocks’ integer marks to zero at both addresses. Choose the height difference π/(log n(B)−log n(A)) and cancel the phase at A with the origin difference. The phase at B then differs by 2π, allowing exact agreement in both ports. The three-port argument treats all real heights and exact circle equality. It gives no quantitative minimum phase separation for nearby heights or independently fitted prime phases."))),
                DescribeRole.Theorem))));
}
