using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class BoyerProblemOneDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/BoyerProblemOne.";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/GraphInvariants/boyerkuenzellylepellico2025wellhued");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A triangle-free Hall partition characterizes the prescribed well-hued sequence.",
        H("Boyer et al. Problem 1"),
        Blocks(
            Describe.Lean(DescribeId.Create("paper-sequence"), DeclarationHandle.Create(Prefix + "PaperSequence"),
                H("The finite well-hued sequence"),
                StatementSource.FromAuthor(Disp(GraphScope("G", Iff(Call("PaperSequence", Ident("G"), Ident("k")),
                    Sequence(Ident("G"), Ident("k"))), finite: true))),
                AssessedProvenance.FromLiterature(Paper),
                Blocks(Paragraph(Text(
                    "For each positive j through the chromatic number, Maximal uses inclusion on vertex sets " +
                    "whose induced graph admits a j-coloring. Each set may use its own coloring. The chromatic " +
                    "number is the natural number card(V) minus k, coerced to the extended naturals."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("hall-partition"), DeclarationHandle.Create(Prefix + "HallPartition"),
                H("The Hall partition of the complement"),
                StatementSource.FromAuthor(Disp(GraphScope("H", Iff(Call("HallPartition", Ident("H"), Ident("k")),
                    Partition(Ident("H"), Ident("k"))), finite: false))),
                AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text(
                    "The set A and its complement partition the carrier. The complement of A is independent " +
                    "in H. Each k-element subset Y of that side has a matching saturating A and Y, with each " +
                    "edge joining the two sides. The Hall condition is stated as the existence of these matchings."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Prefix + "result"),
                H("Characterization throughout the range n ≥ 2k + 2"),
                StatementSource.FromAuthor(Disp(ResultStatement())),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "Problem 1 in Section 3 of arXiv:2506.04993v1 asks for the characterization for " +
                        "connected G with 2k + 1 < n < 3k. In the following specialization, PaperSequence and " +
                        "HallPartition have the expansions above. The strict lower bound gives 2k + 2 ≤ n.")),
                    Paragraph(Math(Disp(PublishedRangeStatement()))),
                    Paragraph(Text(
                        "The Lean theorem quantifies over all finite simple graphs with 2k + 2 ≤ n " +
                        "and every natural number k.")),
                    Paragraph(Text(
                        "In a triangle-free complement each color class of G has at most two vertices. " +
                        "Pairing the two-vertex color classes gives the coloring and matching correspondence " +
                        "on each induced subgraph. The uniform maximal orders force the complement to be " +
                        "triangle-free and its maximum matching size to be k.")),
                    Paragraph(Text(
                        "The tight Tutte deletion count and triple exposure yield a barrier A of size k " +
                        "with independent complement. The pair exposure used in the barrier argument follows " +
                        "from triple exposure. Applying the " +
                        "k-color extension property to Y supplies a matching saturating A and Y.")),
                    Paragraph(Text(
                        "In the reverse direction, for j ≤ k every j-colorable set lies inside A together " +
                        "with a k-element subset of the independent side. This union has a perfect matching. " +
                        "Alternating-path augmentation allows one more vertex whenever the current order is " +
                        "below 2j. For j > k, extend the independent-side part to min(j, n − k) vertices and " +
                        "use a matching on a k-element subset. The resulting maximal orders are 2j through " +
                        "level k and j + k through the chromatic number n − k.")),
                    Paragraph(Text(
                        "At the lower boundary, the connected cycle C₅ has k = 2 and n = 2k + 1. " +
                        "Every maximal independent set has size two because no vertex dominates the cycle " +
                        "and no three vertices are independent. Deleting any vertex gives a bipartite path, " +
                        "and the whole odd cycle requires a third color, which can be used on the deleted vertex. " +
                        "Thus the maximal orders are (2, 4, 5) and the chromatic number is three. " +
                        "The complement is also a five-cycle, whose independence number is two, " +
                        "so it has no independent side of size three as required by the Hall partition.")),
                    Paragraph(Text(
                        "Boyer, Kuenzel, Lyle and Pellico posed Problem 1 and gave the Hall characterization " +
                        "in Theorem 6 for connected graphs with k ≥ 2 and n ≥ 3k. " +
                        "The formal proof uses Mathlib's Tutte theorem to obtain a tight deletion set. " +
                        "Simultaneous exposure of vertices by maximum matchings forces each remaining " +
                        "component to be a singleton."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("boyer-kuenzel-lyle-pellico-2025-problem-one"), ResolutionKind.Proved)))));

    private static Formula ResultStatement()
    {
        var g = Ident("G");
        var k = Ident("k");
        var complement = Call("compl", g);
        return GraphScope("G",
            Imp(Le(Add(Mul(D(2), k), D(2)), Call("card", Ident("V"))),
                Iff(Sequence(g, k), And(Call("CliqueFree", complement, D(3)), Partition(complement, k)))),
            finite: true);
    }

    private static Formula PublishedRangeStatement()
    {
        var g = Ident("G");
        var k = Ident("k");
        var n = Call("card", Ident("V"));
        var complement = Call("compl", g);
        return GraphScope("G",
            Imp(Call("Connected", g),
                Imp(Lt(Add(Mul(D(2), k), D(1)), n),
                    Imp(Lt(n, Mul(D(3), k)),
                        Iff(Call("PaperSequence", g, k),
                            And(Call("CliqueFree", complement, D(3)), Call("HallPartition", complement, k)))))),
            finite: true);
    }

    private static Formula Sequence(Formula g, Formula k)
    {
        var j = Ident("j");
        var s = Ident("S");
        var sets = Call("Set", Ident("V"));
        var nMinusK = new Formula.Binary(Call("card", Ident("V")), FormulaBinaryOperator.Subtract, k);
        var colorable = Call("Colorable", Call("induce", g, Ident("T")), j);
        var predicate = Seq(Open, LambdaLower, Sp, Ident("T"), Colon, Sp, sets, Sp, Mapsto, Sp, colorable, Close);
        var maximal = Call("Maximal", predicate, s);
        var order = Call("ncard", s);
        var sizes = And(Imp(Le(j, k), Eq(order, Mul(D(2), j))),
            Imp(Lt(k, j), Eq(order, Add(j, k))));
        return And(Eq(Call("chromaticNumber", g), Call("toENat", nMinusK)),
            All("j", Ident("Nat"), Imp(Le(D(1), j), Imp(Le(j, nMinusK),
                All("S", sets, Imp(maximal, sizes))))));
    }

    private static Formula Partition(Formula h, Formula k)
    {
        var v = Ident("V");
        var a = Ident("A");
        var b = Call("compl", a);
        var y = Ident("Y");
        var m = Ident("M");
        var sets = Call("Set", v);
        var x = Ident("x");
        var z = Ident("z");
        var cross = All("x", v, All("z", v, Imp(Call("Adj", m, x, z),
            Iff(Call("mem", x, a), Call("mem", z, y)))));
        var matching = Some("M", Call("Subgraph", h), And(Call("IsMatching", m),
            And(Eq(Call("verts", m), Call("union", a, y)), cross)));
        return Some("A", sets, And(Eq(Call("ncard", a), k), And(Call("IsIndepSet", h, b),
            All("Y", sets, Imp(Call("subset", y, b), Imp(Eq(Call("ncard", y), k), matching))))));
    }

    private static Formula GraphScope(string name, Formula body, bool finite)
    {
        var v = Ident("V");
        var graph = All(name, Call("SimpleGraph", v), All("k", Ident("Nat"), body));
        return All("V", Ident("Type"), finite
            ? Seq(OpenBracket, Call("Fintype", v), CloseBracket, Sp, graph)
            : graph);
    }

    private static Formula Ident(string name) => FormulaDsl.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula P(Formula body) => Seq(Open, body, Close);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(P(a), FormulaLogicOperator.And, P(b));
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(P(a), FormulaLogicOperator.Implies, P(b));
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(P(a), FormulaLogicOperator.Iff, P(b));
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
}
