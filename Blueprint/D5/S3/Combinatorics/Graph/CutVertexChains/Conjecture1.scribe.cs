using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CutVertexChains;

internal sealed class CutVertexChainsConjecture1Document : IScribeDocumentDefinition
{
    private const string Result = "D5/S3/Combinatorics/Graph/CutVertexChains/Conjecture1.conjecture_one";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/alghafridossouolory2026connectedsets");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least connected induced set count at fixed order and cut count is the least chain score. All minimizing graphs are represented by the chains attaining it.",
        H("Alghafri–Dossou-Olory Conjecture 1"),
        Blocks(Describe.Lean(
            DescribeId.Create("cut-vertex-chains-conjecture-one"), DeclarationHandle.Create(Result),
            H("The minimum and every equality case"),
            StatementSource.FromAuthor(Disp(Statement())), AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("The objective N counts nonempty vertex sets whose induced graph is connected. The graph score set contains the scores of all finite simple connected graphs of order n with c vertices whose deletion disconnects the graph. The chain score set is formed from the ordered pairs in the statement. The two IsLeast clauses express membership and a lower bound in each score set.")),
                Paragraph(Text("The paper's endpoint orders are p + 1 and q + 1. The rooted gadget of order two is an edge. At order three it is two edges with the root at their common endpoint. For orders at least four it is a cycle. The roots attach to the ends of the path on c vertices, with one shared root when c = 1. Equation (1) is the score of this graph, with l = c − 1 in the Lean chain parameters formula.")),
                Paragraph(Text("Every admissible chain belongs to the unrestricted class. The minimum exists by well-ordering the attainable natural scores. For one cut the rooted-block inequalities classify equality. For two cuts the middle block and both end flowers give a direct comparison. With at least three cuts, strict replacements at deepest obstructions leave a path of cuts with flowers only at its endpoints. Rooted flower equality gives the two gadgets. Every equality graph therefore admits an isomorphism to an ordered chain with the least score, and an isomorphism to any such chain preserves the count."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("alghafri-dossou-olory-2026-cut-vertex-chains"),
                ResolutionKind.Proved)))));

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Bind(Formula quantifier, Formula variable, Formula type, Formula body) =>
        Seq(quantifier, Sp, Par(Seq(variable, Sp, Colon, Sp, type)), Comma, Sp, body);

    private static Formula Statement()
    {
        var n = F.Id("n");
        var c = F.Id("c");
        var m = F.Id("m");
        var v = F.Id("V");
        var g = F.Id("G");
        var p = F.Id("p");
        var q = F.Id("q");
        var chain = Call("chain", p, Seq(c, Minus, D(1)), q);
        var equalityCases = Bind(Exists, p, Naturals, Bind(Exists, q, Naturals,
            Seq(D(1), Leq, Sp, p, Sp, Land, Sp, p, Leq, Sp, q, Sp, Land, Sp,
                p, Plus, q, Plus, c, Eq, n, Sp, Land, Sp,
                Call("connectedSetCount", chain), Eq, m, Sp, Land, Sp,
                Call("Nonempty", Call("GraphIso", g, chain)))));
        var classification = Bind(Forall, v, F.Id("Type"),
            Seq(OpenBracket, Call("Finite", v), CloseBracket, Comma, Sp,
                Bind(Forall, g, Call("SimpleGraph", v),
                    Seq(Call("Connected", g), Implies, Sp, Call("NatCard", v), Eq, n, Implies, Sp,
                        Call("cutCount", g), Eq, c, Implies, Sp,
                        Par(Seq(Call("connectedSetCount", g), Eq, m, Iff, Sp, equalityCases))))));
        var result = Bind(Exists, m, Naturals,
            Seq(Call("IsLeast", Call("orderedChainScores", n, c), m), Sp, Land, Sp,
                Call("IsLeast", Call("connectedGraphScores", n, c), m), Sp, Land, Sp, Par(classification)));
        return Bind(Forall, n, Naturals, Bind(Forall, c, Naturals,
            Seq(D(3), Leq, Sp, n, Implies, Sp, D(1), Leq, Sp, c, Implies, Sp,
                c, Leq, Sp, n, Minus, D(2), Implies, Sp, result)));
    }
}
