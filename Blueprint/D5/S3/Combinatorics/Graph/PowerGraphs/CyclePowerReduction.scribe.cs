using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PowerGraphs;

internal sealed class CyclePowerReductionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerReduction.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/AdjacencyProduct/vasilev2026cyclepowers");

    public DocumentDefinition Create()
    {
        var n = F.Id("n");
        var s = F.Id("s");
        var u = F.Id("U");
        var vertices = Call("Fin", n);
        var subsets = Call("Finset", vertices);
        var size = Card(u);
        var complement = new Formula.Power(u, F.Id("c"));
        var complementSize = Card(complement);
        var edges = Call("edgeCount", n, s, u);
        var complementEdges = Call("edgeCount", n, s, complement);
        var interval = Call("IsCyclicInterval", u);
        var clique = Call("IsClique", Call("metricPower", n, s), Call("toSet", u));
        var degree = Mul(D(2), s);
        var positivePower = Less(D(0), s);
        var interiorOrder = AtMost(Add(degree, D(3)), n);
        var strictGap = All("U", subsets,
            Implies(AtMost(Add(s, D(1)), size), Implies(AtMost(Add(s, D(1)), complementSize),
                Implies(new Formula.Not(interval),
                    AtMost(edges, Sub(IntervalBound(s, size), D(1)))))));

        return DocumentDefinition.Create(ScribeNode.Create(
            "The strict induced-edge gap for nonintervals in powers of a cycle.",
            H("Reduction to the odd base cycle"),
            Blocks(
                Paragraph(DefinitionDsl.Text(
                    "The deficit is the radius times the selected size minus the number of induced edges. "
                    + "In Vasilev's cycle-power problem, a noninterval with both colors large enough "
                    + "has strictly greater deficit than a cyclic interval of the same size.")),
                Node("deficit_compl", "Both colors have the same deficit",
                    ForPower(Implies(Less(degree, n), All("U", subsets,
                        Eq(Sub(Mul(s, size), edges), Sub(Mul(s, complementSize), complementEdges))))),
                    "When 2s < n each vertex has degree 2s. The deficit counts half of the edges "
                    + "crossing the cut, so it agrees for the two colors."),
                Node("edgeCount_le_choose_two", "The pair-count upper bound",
                    ForPower(All("U", subsets, AtMost(edges, ChooseTwo(size)))),
                    "Induced edges are unordered pairs of distinct selected vertices."),
                Node("edgeCount_eq_choose_two_iff", "Equality in the pair-count bound",
                    ForPower(All("U", subsets, IffOf(Eq(edges, ChooseTwo(size)), clique))),
                    "Equality means that every pair of distinct selected vertices is adjacent. "
                    + "The expression toSet views the finset as a set of vertices."),
                Node("edgeCount_le_interval_bound_sub_one", "A noninterval loses at least one edge",
                    ForPower(Implies(positivePower, Implies(interiorOrder, strictGap))),
                    "At order above 2s+3, keep four points alternating in color and remove a surplus "
                    + "point while preserving at least s+1 in each color. Relabeling the survivors in order "
                    + "can only shorten cyclic distances. The opposite color keeps its size and all old edges. "
                    + "Deficit is half the cut count on both colors, so it cannot increase at deletion. "
                    + "At order 2s+3 the complement graph is an odd cycle with step s+1. A clique of size "
                    + "s+1 has one gap of three and all other gaps of two in step order. Two steps give "
                    + "one backward step in the original order, forcing an interval. The coloring at this order "
                    + "retains the alternating quadruple, with two points of each color. The smaller color "
                    + "class therefore fails to be an interval and has a strictly larger deficit.")),
            [
                DocumentEdge.Dependency.Create(
                    GidRef.Create("D5/S3/Combinatorics/Graph/WellCoveredPowerCliqueProduct"))
            ]));
    }

    private static DocumentBlock Node(string name, string title, Formula statement, string prose) =>
        Describe.Lean(DescribeId.Create("cycle-power-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.FromAuthor(Disp(statement)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(DefinitionDsl.Text(prose))), DescribeRole.Theorem);

    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula ForPower(Formula body) => All("n", Naturals(), All("s", Naturals(), body));
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Card(Formula set) => Call("card", set);
    private static Formula ChooseTwo(Formula size) => Call("choose", size, D(2));
    private static Formula IntervalBound(Formula s, Formula k) => Sub(Mul(s, k), ChooseTwo(Add(s, D(1))));
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Less(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula AtMost(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula IffOf(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
}
