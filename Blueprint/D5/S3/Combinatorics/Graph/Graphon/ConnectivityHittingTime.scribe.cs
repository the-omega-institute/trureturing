using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Graphon;

internal sealed class GraphonConnectivityHittingTimeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every fixed connected Lebesgue-measurable symmetric graphon with the lower degree tail ratio tending to zero from above, and every fixed integer K at least two, the probability of equality of the vertex-connectivity and minimum-degree hitting indices tends to one.",
        H("Conjecture 5.1 on graphon hitting times"),
        Blocks(
            Paragraph(DefinitionDsl.Text("Let I be the unit interval. W is fixed, symmetric, Lebesgue-measurable on the square, and connected in the sense that every measurable cut with two positive-measure sides has positive cross integral. The function g is the measure of the closed integral-degree sublevel set. In the W-random process the uniform types are independent, host edges are conditionally independent given the types, and realized edges are ordered uniformly given the host. Both hitting times are first prefix indices. Vertex K-connectivity requires n>K and connectedness after any deletion of at most K−1 vertices.")),
            Describe.Lean(
                DescribeId.Create("graphon-connectivityhittingtime"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Graphon/ConnectivityHittingTime.graphon_conjecture_5_1"),
                H("Conjecture 5.1 on graphon hitting times"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                Seq(FormulaDsl.Id("W"), Sp, Colon, Sp, FormulaDsl.Id("I"), Caret, D(2), To, Sp, FormulaDsl.Id("I"), Comma, Sp, FormulaDsl.Id("Symmetric"), Open, FormulaDsl.Id("W"), Close, Comma, Sp, FormulaDsl.Id("LebesgueMeasurable"), Open, FormulaDsl.Id("W"), Close, Comma, Sp, FormulaDsl.Id("Connected"), Open, FormulaDsl.Id("W"), Close, Comma),
                Seq(Lim, Underscore, Grp(FormulaDsl.Id("t"), To, D(0), Caret, Grp(Plus)), Sp, FormulaDsl.Id("g"), Underscore, FormulaDsl.Id("W"), Open, FormulaDsl.Id("t"), Close, Slash, FormulaDsl.Id("t"), Eq, D(0)),
                Seq(Implies, Sp, Forall, Sp, FormulaDsl.Id("K"), Sp, InMacro, Sp, Seq(Mathbb, Grp(FormulaDsl.Id("N"))), Comma, Sp, FormulaDsl.Id("K"), Sp, Ge, Sp, D(2), Sp, Implies, Sp, Lim, Underscore, Grp(FormulaDsl.Id("n"), To, Infty), Sp, FormulaDsl.Id("P"), Underscore, FormulaDsl.Id("W"), Open, Tau, Underscore, Grp(FormulaDsl.Id("K"), Minus, FormulaDsl.Id("conn")), Open, FormulaDsl.Id("W"), Close, Eq, Tau, Underscore, FormulaDsl.Id("K"), Open, FormulaDsl.Id("W"), Close, Close, Eq, D(1), Dot)
            ]))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Combinatorics/gacituakiwipavez2026graphonhittingtimes")),
                Blocks(Paragraph(DefinitionDsl.Text("For every fixed connected Lebesgue-measurable symmetric graphon with the lower degree tail ratio tending to zero from above, and every fixed integer K at least two, the probability of equality of the vertex-connectivity and minimum-degree hitting indices tends to one. A symmetric measurable representative preserves all relevant degree, cut and distinct-pair sampling quantities almost everywhere. The proof gives a common finite hit with probability tending to one."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("gacitua-kiwi-pavez-2026-graphon-connectivity-hitting-time"), ResolutionKind.Proved))),
        []));
}
