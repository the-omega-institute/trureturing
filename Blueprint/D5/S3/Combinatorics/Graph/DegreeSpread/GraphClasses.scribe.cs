using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.DegreeSpread;

internal sealed class GraphClassesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Analysis/carozarb2026spreads");

    public DocumentDefinition Create()
    {
        var n = Id("n");
        var d = Id("d");
        var g = Id("G");
        var graph = Call("SimpleGraph", Call("Fin", n));
        var order = Call("Perm", Call("Fin", n));
        var o = Id("o");
        var i = Id("i");
        var v = Id("v");
        var s = Id("S");
        var row = Call("backNeighbors", g, o, i);
        var earlier = Call("earlierVertices", o, i);
        var degenerate = Call("IsDegenerate", g, d);
        var maximal = Call("IsMaximalDegenerate", g, d);
        var saturated = Call("IsSaturatedOrder", g, d, o);
        var dTree = Call("IsDTree", g, d);
        var legalOrder = Lt(d, n);

        return DocumentDefinition.Create(ScribeDocument.Create(
            GeneralHeader(Owner, "Construction orders for maximal degeneracy and d-trees.",
                "evidence-not-specified-by-formal-manifest"),
            H("Degeneracy and construction orders"),
            Blocks(
                Node("degeneracy", "Induced-subgraph degeneracy", "IsDegenerate",
                    Iff(degenerate, All("S", Call("Finset", Call("Fin", n)),
                        Implies(NotEqual(s, F.Emptyset),
                            Some("v", s, Le(Call("deg", Call("induce", g, s), v), d))))),
                    "CaroZarb.IsDegenerate measures the degree inside each nonempty induced subgraph of G on Fin n. "
                    + "Deleting edges can only lower degrees, so induced subgraphs suffice for the paper's degeneracy condition.",
                    DescribeRole.Definition),
                Node("edge-maximality", "Edge-maximal degeneracy", "IsMaximalDegenerate",
                    Iff(maximal, And(degenerate, All("H", graph,
                        Implies(Lt(g, Id("H")), new Formula.Not(Call("IsDegenerate", Id("H"), d)))))),
                    "The strict graph order means edge inclusion on the same vertex set.",
                    DescribeRole.Definition),
                Node("back-neighbors", "Earlier neighbors", "mem_backNeighbors",
                    Iff(new Formula.Relation(v, FormulaRelationOperator.MemberOf, row),
                        And(Call("Adj", g, Call("o", i), v), Lt(Call("position", o, v), i))),
                    "The order o maps positions to vertices. Its inverse gives each vertex's position.",
                    DescribeRole.Lemma),
                Node("saturated-order", "Saturated construction order", "IsSaturatedOrder",
                    Iff(saturated, All("i", Call("Fin", n),
                        Equal(new Formula.Absolute(row), Call("min", d, i)))),
                    "Positions are indexed from zero, so there are exactly i earlier vertices at position i.",
                    DescribeRole.Definition),
                Node("maximal-order", "Maximality is equivalent to saturation", "isMaximalDegenerate_iff_exists_saturatedOrder",
                    Iff(maximal, Some("o", order, saturated)),
                    "Backward elimination gives an order with at most d earlier neighbors at every step. "
                    + "A deficient row allows a missing edge to be added while preserving that bound. "
                    + "Saturation conversely attains the edge bound by counting each edge at its later endpoint.",
                    DescribeRole.Theorem, AssessedProvenance.FromLiterature(Source)),
                Node("complete-prefix-rows", "Earlier neighbors in the initial clique", "backNeighbors_eq_earlierVertices",
                    Implies(And(saturated, Le(i, d)), Equal(row, earlier)),
                    "When the index is at most d, saturation fills every available earlier position. "
                    + "This includes position d when it exists.",
                    DescribeRole.Lemma),
                Node("d-tree", "The d-tree condition", "IsDTree",
                    Iff(dTree, And(Le(d, n), Some("o", order,
                        And(saturated, All("i", Call("Fin", n), Implies(Le(d, i), Call("IsClique", g, row))))))),
                    "Saturation gives the initial complete graph on d vertices and makes the graph edge-maximal "
                    + "d-degenerate. Every later vertex has exactly d earlier neighbors, and the clique condition "
                    + "applies to those neighbors.",
                    DescribeRole.Definition),
                Node("degree-lower-bound", "Every degree is at least d", "degree_ge",
                    Implies(And(saturated, legalOrder), All("v", Call("Fin", n), Le(d, Call("deg", g, v)))),
                    "The first d + 1 positions form a clique. Every subsequent vertex has d earlier neighbors.",
                    DescribeRole.Lemma),
                Node("last-degree", "The last vertex has degree d", "degree_last",
                    Implies(And(saturated, legalOrder), Equal(Call("deg", g, Call("o", Subtract(n, Num(1)))), d)),
                    "Every neighbor of the final vertex precedes it, and its saturated row has size d.",
                    DescribeRole.Lemma),
                Node("degree-excess", "Total degree excess", "sum_degree_excess",
                    Implies(maximal,
                        Equal(F.Seq(new Formula.Subscript(F.Sum, F.Seq(v, F.InMacro, Call("Fin", n))), F.Sp,
                                F.Open, Subtract(Call("deg", g, v), d), F.Close),
                            Multiply(d, F.Seq(F.Open, Subtract(Subtract(n, d), Num(1)), F.Close)))),
                    "The sum is over all vertices and subtraction is in the natural numbers. For d < n, "
                    + "the degree lower bound makes each subtraction exact and the handshake identity converts "
                    + "the saturated edge count to total excess. For n ≤ d, each degree is below n, "
                    + "so every summand and the right-hand side are zero.",
                    DescribeRole.Theorem))));
    }

    private static DocumentBlock Node(string id, string title, string name, Formula formula, string prose,
        DescribeRole role, AssessedProvenance? provenance = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + "." + name), H(title),
            StatementSource.FromAuthor(F.Disp(formula)), provenance ?? AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Some(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
