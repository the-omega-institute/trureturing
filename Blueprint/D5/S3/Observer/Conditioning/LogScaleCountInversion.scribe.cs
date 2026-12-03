using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class LogScaleCountInversionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When do counts on fixed height offsets determine both the final displacement of a growing index block and its largest adjacent gap?",
        H("Inverting local counts on indexed blocks"),
        Blocks(
            Paragraph(Text("For block n let h(n) be the final index offset and let the real intensity L(n) tend to positive infinity. At each starting index k≤h(n), the displacement D(n,k,j) of index offset j is nonnegative. The inclusive count C(n,k,a) satisfies D(n,k,j)≤a exactly when j≤C(n,k,a), for a≥0. This permits tied occurrences. Assume that for every fixed a>0, C(n,k,a)/L(n) tends to a uniformly over k≤h(n), and h(n)/L(n) tends to u. Write X(n)=D(n,0,h(n)) and let G(n) be the maximum of D(n,k,1) over 0≤k≤h(n).")),
            Describe.Lean(DescribeId.Create("log-scale-count-inversion"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/LogScaleCountInversion.count_to_mesh"),
                H("The block displacement tends to the scaled endpoint and its mesh vanishes"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("X"), Open, F.Id("n"), Close, Sp, Rightarrow, Sp, F.Id("u"), Sp, Land, Sp,
                    F.Id("G"), Open, F.Id("n"), Close, Sp, Rightarrow, Sp, Num(0)))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Growth makes L(n) positive eventually, so the scaled index is eventually nonnegative and u≥0. Compare the count at u+ε/2 with h(n) after division by L(n), taking each normalized approximation within ε/8. The inclusive bracket gives the upper bound on X(n). For u≥ε use u−ε/2 for the lower bound. For u<ε nonnegative displacement gives the lower bound directly.")),
                    Paragraph(Text("At offset ε/2 the normalized count eventually exceeds ε/4 simultaneously for every retained start. Once L(n)≥4/ε the inclusive bracket at offset index 1 bounds every next gap by ε/2, including the step from the terminal index.")),
                    Paragraph(Text("For the zeta application, the frozen riemannHypothesis declaration in D5.S3.Zeros.GRH places the nontrivial zeros on the critical line. Order the positive ordinates by occurrence with multiplicity. If a start is the one-based ordinal r at height t, use C(a)=N₊(t+a)−r with the right-continuous cumulative count. This counts occurrences after the chosen ordinal, including later occurrences tied with it. Take the Riemann–von Mangoldt formula and the classical RH bound S(t)=O(log t/log log t) as the analytic inputs to this application.")),
                    Paragraph(Text("With L=log(T)/(2π), the main term and the uniform error yield N₊(t+a)−N₊(t)=aL+o(L) for each fixed a>0, uniformly on T≤t≤T+B for fixed B. The jump of N₊ bounds N₊(t)−r by o(L) there, using the same error on the left and right of the jump. If T is the initial height and h/log T tends to λ, first apply the estimate at T and a fixed B>2πλ. The inclusive bracket confines all starts to [T,T+B], which gives the normalized count premise and u=2πλ."))),
                DescribeRole.Theorem))));
}
