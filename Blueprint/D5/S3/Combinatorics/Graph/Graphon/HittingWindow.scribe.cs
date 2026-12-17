using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Graphon;

internal sealed class GraphonHittingWindowDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The early, intermediate, and macroscopic failure probabilities are combined on the common probability space.",
        H("From the common window to the hitting event"),
        Blocks(
            Paragraph(DefinitionDsl.Text("Fix a connected symmetric Borel-measurable graphon W on the unit interval I, with degree tail g. For each n take a probability space of outcomes with law μₙ. A measurable sample map gives the n vertex types and the pair statuses on one outcome. The early and late graphs use cuts one and two of those same statuses. The early selector pₙ is a measurable function of the type vector x in Iⁿ alone. The late cut qₙ is fixed at each n, and 0 ≤ pₙ(x) ≤ qₙ ≤ 1 for every x. Jointₙ requires the sample map to preserve measure from μₙ to the joint window law Jₙ, which samples independent uniform types and uses the fixed-type pair law at pₙ(x) and qₙ.")),
            Paragraph(DefinitionDsl.Text("For each outcome ω, the rank-indexed graphs Gₙ(ω,i) are increasing under graph inclusion for all natural ranks i. The natural ranks earlyRankₙ(ω), lateRankₙ(ω) and lastₙ(ω) are specified for that outcome. Rankₙ means that for μₙ-almost every ω, earlyRankₙ(ω) ≤ lateRankₙ(ω) ≤ lastₙ(ω), and the graphs at those first two ranks equal the early and late window graphs, respectively.")),
            Paragraph(DefinitionDsl.Text("Couplingₙ requires the host-priority sample map from the same outcome space to be measure-preserving from μₙ to the product of the W-random host status law and the independent pair-retention law at log(n)/(2n), with cut zero at n = 0. Read the host graph from the first coordinate and keep its edges whose priority indicators are retained in the second coordinate. Thus, conditional on the host, the thinning uses independent retention marks. The thinned host must be a subgraph of the early window graph for μₙ-almost every outcome.")),
            Paragraph(DefinitionDsl.Text("Write Lₙ(x,s) for the fixed-type expected count of vertices of degree at most r at cut s. The event Bₙ requires Lₙ(x,qₙ) ≤ hₙ and the degree window. The early low-degree set must have size strictly between zero and n−r, the late low-degree set must be empty, and no new edge may join two early low-degree vertices. Write Ptypes,n for the law of n independent uniform types.")),
            Paragraph(DefinitionDsl.Text("For each outcome, the degree hitting set consists of natural ranks i ≤ lastₙ(ω) at which every vertex has degree at least r+1. The connectivity hitting set consists of natural ranks i ≤ lastₙ(ω) at which deleting any set of at most r vertices leaves a connected induced graph. The event Fₙ requires an index that is the least element of both hitting sets.")),
            Describe.Lean(
                DescribeId.Create("graphon-hittingwindow"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Graphon/HittingWindow.graphon_coincidentHits_tendsto_one_of_common_law"),
                H("From the common window to the hitting event"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                Seq(FormulaDsl.Id("g"), Open, FormulaDsl.Id("t"), Close, Eq, FormulaDsl.Id("o"), Open, FormulaDsl.Id("t"), Close, Sp, Open, FormulaDsl.Id("t"), To, D(0), Caret, Grp(Plus), Close, Comma, Sp, FormulaDsl.Id("r"), Sp, InMacro, Sp, Seq(Mathbb, Grp(FormulaDsl.Id("N"))), Comma, Sp, Forall, Sp, FormulaDsl.Id("n"), Comma, Sp, FormulaDsl.Id("Joint"), Underscore, FormulaDsl.Id("n"), Sp, Land, Sp, FormulaDsl.Id("q"), Underscore, FormulaDsl.Id("n"), Gt, D(0), Comma),
                Seq(FormulaDsl.Id("q"), Underscore, FormulaDsl.Id("n"), To, D(0), Comma, Sp, FormulaDsl.Id("h"), Underscore, FormulaDsl.Id("n"), To, Infty, Comma, Sp, FormulaDsl.Id("q"), Underscore, FormulaDsl.Id("n"), Sp, FormulaDsl.Id("h"), Underscore, FormulaDsl.Id("n"), Caret, D(2), To, D(0), Comma),
                Seq(Open, Forall, Sp, FormulaDsl.Id("x"), Comma, Sp, FormulaDsl.Id("L"), Underscore, FormulaDsl.Id("n"), Open, FormulaDsl.Id("x"), Comma, FormulaDsl.Id("q"), Underscore, FormulaDsl.Id("n"), Close, Sp, Le, Sp, FormulaDsl.Id("h"), Underscore, FormulaDsl.Id("n"), Sp, Implies, Sp, FormulaDsl.Id("L"), Underscore, FormulaDsl.Id("n"), Open, FormulaDsl.Id("x"), Comma, FormulaDsl.Id("p"), Underscore, FormulaDsl.Id("n"), Open, FormulaDsl.Id("x"), Close, Close, Sp, Le, Sp, FormulaDsl.Id("h"), Underscore, FormulaDsl.Id("n"), Close, Sp, Quad, Sp, FormulaDsl.Id("eventually"), Comma),
                Seq(FormulaDsl.Id("P"), Underscore, Grp(FormulaDsl.Id("types"), Comma, FormulaDsl.Id("n")), Open, FormulaDsl.Id("h"), Underscore, FormulaDsl.Id("n"), Sp, Lt, Sp, FormulaDsl.Id("L"), Underscore, FormulaDsl.Id("n"), Open, FormulaDsl.Id("x"), Comma, FormulaDsl.Id("q"), Underscore, FormulaDsl.Id("n"), Close, Close, To, D(0), Comma, Sp, FormulaDsl.Id("J"), Underscore, FormulaDsl.Id("n"), Open, FormulaDsl.Id("B"), Underscore, FormulaDsl.Id("n"), Close, To, D(1), Comma),
                Seq(FormulaDsl.Id("Rank"), Underscore, FormulaDsl.Id("n"), Sp, Land, Sp, FormulaDsl.Id("Coupling"), Underscore, FormulaDsl.Id("n"), Sp, Quad, Sp, FormulaDsl.Id("eventually")),
                Seq(Implies, Sp, Lim, Underscore, Grp(FormulaDsl.Id("n"), To, Infty), Sp, Mu, Underscore, FormulaDsl.Id("n"), Open, FormulaDsl.Id("F"), Underscore, FormulaDsl.Id("n"), Close, Eq, D(1), Dot)
            ]))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("The early, intermediate, and macroscopic failure probabilities are combined on the common probability space. Each nonexceptional sample supplies a finite prefix that is the first hit for both properties."))),
                DescribeRole.Theorem)),
        []));
}
