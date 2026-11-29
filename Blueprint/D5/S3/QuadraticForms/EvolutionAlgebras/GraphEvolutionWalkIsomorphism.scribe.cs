using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class GraphEvolutionWalkIsomorphismDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuadraticForms/EvolutionAlgebras/GraphEvolutionWalkIsomorphism.";
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");
    private static readonly LibraryNoteRef Original =
        LibraryNoteRef.Create("D5/L/QuadraticForms/cadavidrodriguez2018graphwalk");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Question 26 for finite connected nontrivial simple graphs over the reals",
        H("Graph and random-walk evolution algebras"),
        Blocks(
            Describe.Lean(DescribeId.Create("graph-product"), DeclarationHandle.Create(Prefix + "graphProduct"),
                H("The adjacency evolution product"), StatementSource.FromAuthor(GraphFormula()),
                AssessedProvenance.FromLiterature(Original),
                Blocks(Paragraph(Text("The product is the bilinear map on real coordinate vectors "
                    + "whose distinct coordinate basis vectors multiply to zero and whose ith square "
                    + "is the ith adjacency row of the finite simple graph."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("random-walk-product"),
                DeclarationHandle.Create(Prefix + "randomWalkProduct"),
                H("The random-walk evolution product"), StatementSource.FromAuthor(WalkFormula()),
                AssessedProvenance.FromLiterature(Original),
                Blocks(Paragraph(Text("The random-walk product has the same zero mixed products, "
                    + "and divides the ith adjacency row by the real cast of the degree of vertex i. "
                    + "In the connected nontrivial case this degree is positive."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Prefix + "result"),
                H("Question 26"), StatementSource.FromAuthor(ResultFormula()),
                AssessedProvenance.FromRepo(Survey, Original),
                Blocks(
                    Paragraph(Text("An arbitrary real multiplication-preserving linear equivalence "
                        + "has orthogonal columns. Pulling a target basis vector back through its inverse "
                        + "shows that each column is supported on a single class of vertices with equal "
                        + "neighborhoods. A nonzero determinant term matches the vertices within those "
                        + "classes. Restricting the square identity to a class transports adjacency "
                        + "and hence degrees. Comparing squared lengths of class indicators gives "
                        + "the length at the head of each edge as the squared length at its tail "
                        + "divided by the tail degree.")),
                    Paragraph(Text("Connectivity makes the positive scale constant everywhere or "
                        + "alternating between two nonempty degree-constant sides. Conversely, "
                        + "constant degree scaling in the regular case and positive real cube-root "
                        + "scaling on the two sides in the biregular case preserve the two products.")),
                    Paragraph(Text("This settles only the isomorphism clause. The separate null-homomorphism "
                        + "clause in Conjecture 1 is outside this declaration. The singleton is excluded "
                        + "because the source convention uses positive-length connectivity and the walk "
                        + "product would otherwise divide by a zero degree."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kaygorodov2026-question-26-graph-random-walk"),
                    ResolutionKind.Proved)))));

    private static Formula V(string name) => F.Id(name);
    private static Formula C(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Ex(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Inst(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Sp, body);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(Parenthesized(a), FormulaLogicOperator.And, Parenthesized(b));
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(Parenthesized(a), FormulaLogicOperator.Implies, Parenthesized(b));
    private static Formula Iff(Formula a, Formula b) =>
        new Formula.Logic(Parenthesized(a), FormulaLogicOperator.Iff, Parenthesized(b));
    private static Formula Eq(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Parenthesized(Formula f) => Seq(Open, f, Close);
    private static Formula Real() => Seq(Mathbb, Grp(V("R")));
    private static Formula Nat() => Seq(Mathbb, Grp(V("N")));
    private static Formula Coordinates() => new Formula.TypeArrow(V("V"), Real());
    private static Formula Graph() => C("graphProduct", V("G"));
    private static Formula Walk() => C("randomWalkProduct", V("G"));

    private static Formula GraphScope(Formula body, bool nontrivial = false)
    {
        var graph = All("G", C("SimpleGraph", V("V")),
            Inst(C("DecidableRel", C("Adj", V("G"))), body));
        return All("V", V("Type"), Inst(C("Fintype", V("V")),
            Inst(C("DecidableEq", V("V")), nontrivial
                ? Inst(C("Nontrivial", V("V")), graph)
                : graph)));
    }

    private static Formula ProductFormula(Formula product, bool normalized)
    {
        var i = V("i");
        var j = V("j");
        var adjacency = C("adjMatrix", Real(), V("G"), i, j);
        var degreeCast = new Formula.Apply(Seq(Operatorname, Grp(V("Nat"), Dot, V("cast"))),
            [C("degree", V("G"), i)]);
        var coefficient = normalized
            ? Seq(Frac, Grp(adjacency), Grp(Parenthesized(Seq(degreeCast, Colon, Sp, Real()))))
            : adjacency;
        var term = new Formula.Binary(coefficient, FormulaBinaryOperator.Multiply,
            Parenthesized(new Formula.Binary(C("x", i), FormulaBinaryOperator.Multiply, C("y", i))));
        var sum = Seq(new Formula.Subscript(Sum, Seq(i, Sp, InMacro, Sp, V("V"))), Sp, term);
        var value = new Formula.Apply(product, [V("x"), V("y"), j]);
        return Disp(GraphScope(All("x", Parenthesized(Coordinates()),
            All("y", Parenthesized(Coordinates()), All("j", V("V"), Eq(value, sum))))));
    }

    private static Formula GraphFormula() => ProductFormula(Graph(), false);
    private static Formula WalkFormula() => ProductFormula(Walk(), true);

    private static Formula DegreeOn(string degree, string side) =>
        Ex(degree, Nat(), All("v", V("V"), Imp(
            new Formula.Relation(V("v"), FormulaRelationOperator.MemberOf, V(side)),
            Eq(C("degree", V("G"), V("v")), V(degree)))));

    private static Formula Biregular()
    {
        var s = V("s");
        var t = V("t");
        var cover = Eq(Seq(s, Sp, Cup, Sp, t), C("univ"));
        var body = And(C("Nonempty", s), And(C("Nonempty", t), And(cover,
            And(C("IsBipartiteWith", V("G"), s, t), And(DegreeOn("r", "s"), DegreeOn("q", "t"))))));
        return Ex("s", C("Set", V("V")), Ex("t", C("Set", V("V")), body));
    }

    private static Formula ResultFormula()
    {
        var regular = Ex("d", Nat(), C("IsRegularOfDegree", V("G"), V("d")));
        var degrees = new Formula.Logic(Parenthesized(regular),
            FormulaLogicOperator.Or, Parenthesized(Biregular()));
        return Disp(GraphScope(Imp(C("Connected", V("G")),
            Iff(C("Isomorphic", Graph(), Walk()), degrees)), nontrivial: true));
    }
}
