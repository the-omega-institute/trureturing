using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyColoring;

internal sealed class BaratBoyadzhiyskaFreschiQuestion67RefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/baratboyadzhiyskafreschi2026rainbow");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For each natural degree surplus there is a connected finite abelian Cayley graph with a pair that no generator-based two-edge-coloring can rainbow connect.",
        H("Generator-based rainbow coloring at arbitrary Cayley degree surplus"),
        Blocks(
            Node("GeneratorBasedRC2", "Generator-based rainbow two-coloring", ColoringStatement(),
                "Write G(S) for SimpleGraph.addCayley S and Adj(S,x,y) for its adjacency. "
                    + "The color function on ordered vertex pairs is symmetric on edges, hence gives "
                    + "an undirected edge coloring. Each generator receives a constant color across all its translates. "
                    + "Distinct nonadjacent endpoints require a two-edge path of different colors. Adjacent "
                    + "endpoints already have a one-edge rainbow path. "
                    + "[Page 11](https://arxiv.org/pdf/2609.11437v1#page=11) and "
                    + "[Remark 1.2](https://arxiv.org/pdf/2609.11437v1#page=2).",
                DescribeRole.Definition, false),
            Node("claim", "The general Cayley question", IffOf(F.Id("claim"), ClaimStatement()),
                "Question 6.7 asks whether a universal degree surplus guarantees a generator-based rc2-coloring. "
                    + "The group and inverse-closed generating set are fixed in each presentation. "
                    + "AddGroup allows a noncommutative group in additive notation. Connectedness means every "
                    + "vertex is reachable from the identity. The degree is the cardinality of the neighbor set "
                    + "and the bound is taken in the reals. "
                    + "[Question 6.7](https://arxiv.org/pdf/2609.11437v1#page=12).",
                DescribeRole.Definition, false),
            Node("H", "Elementary abelian layer", LayerStatement(),
                "H(m) is the additive group of all functions from Fin m into ZMod 2.",
                DescribeRole.Definition, true),
            Node("A", "Product group", ProductStatement(),
                "A(m) is the product of the cyclic group of order four with H(m).",
                DescribeRole.Definition, true),
            Node("generators", "Generators of the product graph", GeneratorStatement(),
                "The finite set S(T) consists of all elements whose first coordinate is one or three, "
                    + "and those with first coordinate zero whose second coordinate belongs to T.",
                DescribeRole.Definition, true),
            Node("exact_surplus", "Exact natural surplus and the obstructed pair", ExactStatement(),
                "For k choose m = k, since 2^k exceeds k, and take k elements from the nonzero elements of H(m). "
                    + "Negation preserves the generator set, which omits zero. Every odd-coordinate vertex is adjacent "
                    + "to zero. Every even-coordinate vertex is reachable through (1,0). The difference map from "
                    + "a vertex's neighbors to the generators is bijective. Disjointness of the two generator layers "
                    + "gives degree 2 times 2^m plus k, on 4 times 2^m vertices. "
                    + "The vertices 0 and z = (2,0) are distinct and nonadjacent. Any common neighbor u of 0 and z has "
                    + "first coordinate one or three. In either case 2 minus that coordinate equals the coordinate, "
                    + "and negation on H(m) is the identity. Therefore z - u = u. Every color function constant on "
                    + "generator translates assigns the same color to the two edges 0,u and u,z.",
                DescribeRole.Theorem, true),
            Node("result", "Negative answer for every real threshold", new Formula.Not(Paren(ClaimStatement())),
                "For any real C choose a natural number k at least C. The exact-surplus construction "
                    + "satisfies the proposed minimum-degree bound. The specified nonadjacent pair has "
                    + "equal colors on the two edges of every two-edge route in every generator-based coloring. "
                    + "With two colors a rainbow path between nonadjacent vertices must have exactly two edges. "
                    + "Thus the general fixed-presentation Cayley alternative of Question 6.7 is false. "
                    + "[Published question](https://arxiv.org/pdf/2609.11437v1#page=12).",
                DescribeRole.Theorem, true, new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("barat-boyadzhiyska-freschi-2026-cayley-rainbow"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Node(string declaration, string title, Formula formula,
        string prose, DescribeRole role, bool repo, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(declaration.ToLowerInvariant().Replace("_", "-")),
            DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)),
            repo ? AssessedProvenance.FromRepo(Source) : AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula ColoringStatement()
    {
        var a = F.Id("A");
        var s = F.Id("S");
        var x = F.Id("x");
        var y = F.Id("y");
        var w = F.Id("w");
        var symmetric = All("x", a, All("y", a,
            Imp(Adj(s, x, y), Eq(Color(x, y), Color(y, x)))));
        var rainbow = All("x", a, All("y", a, Imp(Ne(x, y),
            Imp(Not(Adj(s, x, y)), ExistsIn("w", a,
                And(Adj(s, x, w), And(Adj(s, w, y), Ne(Color(x, w), Color(w, y)))))))));
        return All("A", Constant("Type"), Instance(Call("AddGroup", a), All("S", Call("Set", a),
            IffOf(Call("GeneratorBasedRC2", s), ExistsIn("c", ColorType(a),
                And(symmetric, And(GeneratorConstant(a, s), rainbow)))))));
    }

    private static Formula ClaimStatement()
    {
        var c = F.Id("C");
        var a = F.Id("A");
        var s = F.Id("S");
        var v = F.Id("v");
        var bound = All("v", a, Rel(Threshold(a, c), FormulaRelationOperator.LessThanOrEqual, Degree(s, v)));
        return ExistsIn("C", Reals(), All("A", Constant("Type"),
            Instance(Call("AddGroup", a), Instance(Call("Fintype", a), All("S", Call("Set", a),
                Imp(Not(Member(D(0), s)), Imp(InverseClosed(a, s), Imp(Call("Connected", Call("G", s)),
                    Imp(bound, Call("GeneratorBasedRC2", s))))))))));
    }

    private static Formula LayerStatement()
    {
        var m = F.Id("m");
        return All("m", Nat(), Eq(Call("H", m), Seq(Open, Call("Fin", m), Sp, To, Sp, Call("ZMod", D(2)), Close)));
    }

    private static Formula ProductStatement()
    {
        var m = F.Id("m");
        return All("m", Nat(), Eq(Call("A", m), Seq(Call("ZMod", D(4)), Sp, Times, Sp, Call("H", m))));
    }

    private static Formula GeneratorStatement()
    {
        var m = F.Id("m");
        var t = F.Id("T");
        var a = F.Id("a");
        var h = F.Id("h");
        return All("m", Nat(), All("T", Call("Finset", Call("H", m)),
            All("a", Call("ZMod", D(4)), All("h", Call("H", m),
                IffOf(Member(Pair(a, h), Call("S", t)),
                    Or(Eq(a, D(1)), Or(Eq(a, D(3)), And(Eq(a, D(0)), Member(h, t)))))))));
    }

    private static Formula ExactStatement()
    {
        var k = F.Id("k");
        var m = F.Id("m");
        var t = F.Id("T");
        var a = Call("A", m);
        var s = Call("S", t);
        var z = Pair(D(2), D(0));
        var v = F.Id("v");
        var u = F.Id("u");
        var same = All("c", ColorType(a), Imp(GeneratorConstant(a, s),
            All("u", a, Imp(Adj(s, D(0), u), Imp(Adj(s, u, z), Eq(Color(D(0), u), Color(u, z)))))));
        var degree = All("v", a, Eq(Degree(s, v), Threshold(a, k)));
        return All("k", Nat(), ExistsIn("m", Nat(), ExistsIn("T", Call("Finset", Call("H", m)),
            And(Not(Member(D(0), t)), And(Eq(Card(t), k),
                And(Not(Member(D(0), s)), And(InverseClosed(a, s),
                    And(Call("Connected", Call("G", s)), And(degree,
                        And(Ne(D(0), z), And(Not(Adj(s, D(0), z)), same)))))))))));
    }

    private static Formula GeneratorConstant(Formula a, Formula s)
    {
        var g = F.Id("g");
        var x = F.Id("x");
        var y = F.Id("y");
        return All("g", a, Imp(Member(g, s), All("x", a, All("y", a,
            Eq(Color(x, Add(x, g)), Color(y, Add(y, g)))))));
    }

    private static Formula InverseClosed(Formula a, Formula s) =>
        All("g", a, Imp(Member(F.Id("g"), s), Member(Seq(Minus, F.Id("g")), s)));
    private static Formula Color(Formula x, Formula y) => Call("c", x, y);
    private static Formula ColorType(Formula a) =>
        Seq(a, Sp, To, Sp, a, Sp, To, Sp, Call("Fin", D(2)));
    private static Formula Degree(Formula s, Formula v) => Call("deg", Call("G", s), v);
    private static Formula Adj(Formula s, Formula x, Formula y) => Call("Adj", s, x, y);
    private static Formula Threshold(Formula a, Formula c) => Add(new Formula.Fraction(Card(a), D(2)), c);
    private static Formula Card(Formula a) => Seq(Lvert, Sp, a, Sp, Rvert);
    private static Formula Pair(Formula x, Formula y) => Seq(Open, x, Comma, Sp, y, Close);
    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Reals() => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Constant(string name) => new Formula.NamedConstant(FormulaIdentifier.Create(name));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula ExistsIn(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula Instance(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Comma, Sp, body);
    private static Formula Rel(Formula x, FormulaRelationOperator op, Formula y) => new Formula.Relation(x, op, y);
    private static Formula Eq(Formula x, Formula y) => Rel(x, FormulaRelationOperator.Equal, y);
    private static Formula Ne(Formula x, Formula y) => Rel(x, FormulaRelationOperator.NotEqual, y);
    private static Formula Member(Formula x, Formula y) => Rel(x, FormulaRelationOperator.MemberOf, y);
    private static Formula Add(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Add, y);
    private static Formula Paren(Formula x) => Seq(Open, x, Close);
    private static Formula Not(Formula x) => new Formula.Not(Paren(x));
    private static Formula Logic(Formula x, FormulaLogicOperator op, Formula y) => new Formula.Logic(Paren(x), op, Paren(y));
    private static Formula And(Formula x, Formula y) => Logic(x, FormulaLogicOperator.And, y);
    private static Formula Or(Formula x, Formula y) => Logic(x, FormulaLogicOperator.Or, y);
    private static Formula Imp(Formula x, Formula y) => Logic(x, FormulaLogicOperator.Implies, y);
    private static Formula IffOf(Formula x, Formula y) => Logic(x, FormulaLogicOperator.Iff, y);
}
