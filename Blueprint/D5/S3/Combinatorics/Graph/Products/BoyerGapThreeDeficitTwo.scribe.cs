using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Products;

internal sealed class BoyerGapThreeDeficitTwoDocument : IScribeDocumentDefinition
{
    private const string Result = "D5/S3/Combinatorics/Graph/Products/BoyerGapThreeDeficitTwo.result";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/boyerkuenzellylepellico2025wellhued");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Let G be a finite simple graph and let a1 and a2 be natural numbers with a1 ≥ 4. " +
        "If every inclusion-maximal independent set has at least a1 vertices, every inclusion-maximal " +
        "vertex set inducing a bipartite subgraph has order a2 = a1 + 3 (first gap three), " +
        "and G has order a2 + 2 (a two-vertex deficit), then G has a vertex of degree at most one.",
        H("The two-vertex deficit at first gap three"),
        Blocks(Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Result),
            H("A vertex of degree at most one"), StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("In the classification question at the end of Section 5 of arXiv:2506.04993v1, " +
                    "take the order of the graph to be two more than the common maximal induced bipartite order. " +
                    "The obstruction applies to any finite simple graph, including disconnected graphs. " +
                    "Maximality is by inclusion, and bipartiteness is expressed by two-colorability of the induced graph.")),
                Paragraph(Text("Assume every vertex has degree at least two. Finiteness allows any bipartite " +
                    "set to be extended to a maximal one. The common maximal bipartite order a2 and the " +
                    "total order a2 + 2 leave exactly two omitted vertices for every such set. " +
                    "Each color class of the nonisolated vertices, together with " +
                    "the isolates, is maximal independent. An omitted vertex with no neighbor in that side " +
                    "could be inserted after recoloring the isolates. Adding the two independent-set size " +
                    "lower bounds counts each isolate twice, giving at least 2a1 − a2 = a1 − 3 isolates " +
                    "by the first-gap equation. The bound a1 ≥ 4 guarantees at least one isolate in every " +
                    "such set. Each isolate has open neighborhood equal to the omitted pair.")),
                Paragraph(Text("A three-coloring supplies three disjoint omitted pairs by extending each " +
                    "union of two color classes. The three sets of isolates are disjoint by their exact " +
                    "neighborhoods, and they avoid all three pairs. If an isolate of one retained set " +
                    "belonged to a second omitted pair, an isolate for that second pair could be inserted " +
                    "into the first set by recoloring the first isolate to match the other neighbor. " +
                    "The six omitted vertices and at least three times the difference between a1 and three " +
                    "isolates fit into a1 plus five vertices, so a1 is four and the graph has nine vertices. " +
                    "Each pair contributes at least one isolate. Together the isolates form an " +
                    "independent triple and dominate all six omitted vertices, contrary to the " +
                    "lower bound of four on maximal independent sets.")),
                Paragraph(Text("Every omitted pair must therefore be an edge, since an independent pair " +
                    "would allow a third color. Extend one such edge to a maximal bipartite set. A vertex " +
                    "whose neighborhood is that edge makes a triangle with it and must be omitted. Both of " +
                    "its neighbors were retained, so the new omitted pair is independent, a contradiction.")),
                Paragraph(Text("The bound a1 ≥ 4 is sharp. Join one vertex of a K4 to two opposite vertices " +
                    "of a C4. The resulting graph has minimum degree two. Every maximal independent set " +
                    "contains one clique vertex and two cycle vertices. The attached clique vertex leaves " +
                    "an independent pair available on the cycle, and the other clique vertices leave the " +
                    "whole cycle available. For k ≥ 2, any selection of at most k clique vertices extends " +
                    "to a k-colorable set containing the whole cycle. The two attached cycle vertices share " +
                    "a color that can differ from the attached clique vertex's color. Thus a maximal set " +
                    "contains the whole cycle and min(k, 4) clique vertices. The maximal induced k-colorable " +
                    "orders for k = 1 through 4 are (3, 6, 7, 8), giving a2 = a1 + 3 and n = a2 + 2 at a1 = 3. " +
                    "The mathematical argument and exact finite enumeration of all 256 vertex subsets verify " +
                    "this example, which remains uncompiled in Lean. " +
                    "[Issue comment](https://github.com/the-omega-institute/trureturing/issues/41450#issuecomment-7499852401)")),
                Paragraph(Text("The hypotheses give at least nine vertices. In the connected case this " +
                    "makes every degree positive, so the vertex furnished by the theorem has degree one. " +
                    "The classification for general first-gap-three graphs remains open."))),
            DescribeRole.Theorem)), []));

    private static Formula Statement()
    {
        var vertices = F.Id("V");
        var graph = F.Id("G");
        var a1 = F.Id("a1");
        var a2 = F.Id("a2");
        var set = F.Id("S");
        var candidate = F.Id("T");
        var vertex = F.Id("v");
        var nat = F.Id("Nat");
        var finsets = Call("Finset", vertices);
        var induced = Call("induce", graph, Seq(Open, candidate, Colon, Sp, Call("Set", vertices), Close));
        Formula Maximal(Formula p, Formula members) => Call("Maximal",
            Seq(Open, LambdaLower, Sp, candidate, Colon, Sp, finsets, Sp, Mapsto, Sp, p, Close), members);
        var independentSet = F.Id("I");
        var independent = All("I", finsets,
            Imp(Maximal(Call("IsIndepSet", graph, candidate), independentSet),
                Le(a1, Call("card", independentSet))));
        var bipartite = All("S", finsets,
            Imp(Maximal(Call("Colorable", induced, D(2)), set), Eq(Call("card", set), a2)));
        var conclusion = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("v"),
            vertices, Le(Call("degree", graph, vertex), D(1)));
        var statement = All("G", Call("SimpleGraph", vertices), All("a1", nat, All("a2", nat,
            Imp(Le(D(4), a1), Imp(Eq(a2, Add(a1, D(3))), Imp(Eq(Call("card", vertices), Add(a2, D(2))),
                Imp(independent, Imp(bipartite, conclusion))))))));
        return Disp(Seq(Forall, Sp, Open, vertices, Colon, Sp, F.Id("Type"), Close, Sp,
            OpenBracket, Call("Fintype", vertices), CloseBracket, Comma, Sp, statement));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
}
