using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpanningCycleIntersection;

internal sealed class DubinskyChaoMassriTaubinDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.";
    private static readonly LibraryNoteRef Later =
        LibraryNoteRef.Create("D5/L/GraphInvariants/dubinsky2024lowerbounds");
    private static readonly LibraryNoteRef Earlier =
        LibraryNoteRef.Create("D5/L/GraphInvariants/dubinsky2024threeaspects");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp spanning-tree cycle intersection bound and comparison at fixed order and size.",
        H("Dubinsky–Chao–Massri–Taubin Conjecture 17 and Dubinsky–Massri–Taubin Conjecture 22"),
        Blocks(
            DescribeDefinition("SpanningTree", "Spanning trees",
                Iff(Member(Id("T"), App("SpanningTree", Id("G"))),
                    And(LeqOf(Id("T"), Id("G")), App("IsTree", Id("T")))),
                "The ambient graph and each tree are simple graphs on the same finite vertex type."),
            DescribeDefinition("chords", "Chords", Eq(App("chords", Id("G"), Id("T")),
                Seq(App("E", Id("G")), Setminus, App("E", Id("T")))),
                "All edges are unordered pairs of vertices."),
            DescribeDefinition("fundamentalCycle", "Fundamental cycles",
                Eq(App("fundamentalCycle", Id("T"), Id("c")),
                    Seq(new Formula.SetLiteral([Id("c")]), Cup, App("PathEdges", Id("T"), Id("c")))),
                "The unique tree path joins the endpoints of the chord. Inserting the chord gives the fundamental cycle. Its only edge outside the tree is the chord itself."),
            DescribeDefinition("terminalPair", "Terminal edges",
                Eq(App("terminalPair", Id("T"), Id("c")),
                    new Formula.SetLiteral([App("first", Id("P")), App("last", Id("P"))])),
                "P is the unique tree path for the chord c. Reversing P interchanges the two terminal edges. Chords have paths of length at least two."),
            DescribeDefinition("intersectingPairs", "Intersecting pairs",
                Iff(Member(Id("A"), App("intersectingPairs", Id("G"), Id("T"))),
                    And(App("TwoChordSubset", Id("A"), Id("G"), Id("T")),
                        App("ShareTreeEdge", Id("A"), Id("T")))),
                "A ranges over two-element subsets of the chords. A pair qualifies if a single tree edge belongs to both fundamental cycles. Distinct cycles cannot share a chord."),
            DescribeDefinition("score", "The spanning-tree intersection score",
                Eq(App("score", Id("G"), Id("T")), App("card", App("intersectingPairs", Id("G"), Id("T")))),
                "Each qualifying unordered pair contributes one."),
            DescribeDefinition("lowerBound", "The sharp lower bound",
                Eq(App("L", Id("N"), Nu), new Formula.Binary(
                    Mul(Id("N"), App("choose", Id("q"), new Formula.Number(2))),
                    FormulaBinaryOperator.Add, Mul(Id("q"), Id("r")))),
                "N is the number of tree edges and ν is the number of chords. For positive N, q and r are the quotient and remainder of 2ν by N. The one-vertex computation uses its empty chord set directly."),
            DescribeDefinition("NuRegular", "Regularity at fixed cyclomatic number",
                Regularity(),
                "These are degrees in G. In the induced graph with the center removed they are q and q+1. The degree requirement is vacuous at order one."),
            DescribeDefinition("mstci", "The graph's minimum intersection score",
                Eq(App("mstci", Id("G")), App("min", App("TreeScores", Id("G")))),
                "TreeScores is the set of scores of all spanning trees of G. A connected graph has a spanning tree, so its minimum is attained. The totalized definition returns zero when this set is empty."),
            Describe.Lean(DescribeId.Create("dubinsky-spanning-cycle-result"),
                DeclarationHandle.Create(Prefix + "result"), H("Comparison at equal order and size"),
                StatementSource.FromAuthor(Disp(Comparison())),
                AssessedProvenance.FromRepo(Later, Earlier),
                Blocks(
                    Paragraph(Text("V and W are arbitrary finite vertex types. The two papers call the cyclomatic number ν and μ respectively. Both source labels refer to the same comparison.")),
                    Paragraph(Text("Deleting a first terminal edge separates its outer endpoint from the remaining path. A shared second terminal edge determines which side contains the rest of both paths. Reversing the paths gives the same argument for the last edge. Thus the unordered terminal pair determines both endpoints of the chord.")),
                    Paragraph(Text("Count the chords incident to each tree edge as a terminal edge. Each chord contributes twice. Pairs counted in a fiber of this incidence relation intersect, and injectivity makes the unordered pairs from different fibers disjoint. Summing the binomial counts gives a lower bound on every spanning-tree score.")),
                    Paragraph(Text("The integer product of two consecutive differences from q is nonnegative. It gives an affine lower bound for each binomial count with equality at q and q+1. Summing uses the quotient and remainder of twice the chord count. The number of tree edges is one less than the order, so the bound depends only on order and size.")),
                    Paragraph(Text("In the star all chord paths have two edges. Every intersecting pair is counted in a terminal fiber, and each fiber size is the degree of its leaf minus one. The regularity condition makes each size q or q+1, giving equality. With zero chords every score is zero. At order one both graphs are edgeless trees and have minimum score zero."))),
                DescribeRole.Theorem, openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("dubinsky-chao-massri-taubin-spanning-cycle-intersection"), ResolutionKind.Proved)))));

    private static DocumentBlock DescribeDefinition(string name, string title, Formula formula, string description) =>
        Describe.Lean(DescribeId.Create("dubinsky-spanning-cycle-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(Later, Earlier), Blocks(Paragraph(Text(description))), DescribeRole.Definition);

    private static Formula Comparison()
    {
        var v = Id("V");
        var w = Id("W");
        var g = Id("G");
        var h = Id("H");
        var comparison = LeqOf(App("mstci", g), App("mstci", h));
        var equalOrder = Eq(App("card", v), App("card", w));
        var equalSize = Eq(App("card", App("E", g)), App("card", App("E", h)));
        var condition = Imp(App("NuRegular", g), Imp(App("Connected", h),
            Imp(equalOrder, Imp(equalSize, comparison))));
        return All("V", Id("FiniteType"), All("W", Id("FiniteType"),
            All("G", App("SimpleGraph", v), All("H", App("SimpleGraph", w), condition))));
    }

    private static Formula Regularity()
    {
        var g = Id("G");
        var u = Id("u");
        var x = Id("x");
        var degree = App("degree", g, x);
        var balanced = Or(Eq(degree, Add(Id("q"), new Formula.Number(1))),
            Eq(degree, Add(Id("q"), new Formula.Number(2))));
        var center = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("u"), Id("V"),
            And(App("Universal", g, u), All("x", Id("V"), Imp(NeqOf(x, u), balanced))));
        return Iff(App("NuRegular", g), center);
    }

    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula Member(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula App(string name, params Formula[] args) => new Formula.Apply(Id(name), [.. args]);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula NeqOf(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.NotEqual, b);
    private static Formula LeqOf(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Or(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Or, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
}
