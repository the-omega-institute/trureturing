using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CartesianProduct;

internal sealed class TepehLimitedDominationRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/AdjacencyProduct/tepeh2026cartesianlimiteddomination");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A connected graph of order 21 has 1-limited domination number 15 and a Cartesian square with a 1-limited dominating set of size 313.",
        H("Tepeh's Cartesian product question for 1-limited domination"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("tepeh-one-limited-dominating"),
                DeclarationHandle.Create(Prefix + "IsOneLimitedDominating"),
                H("A dominating set with at most one outside neighbor"),
                StatementSource.FromAuthor(Disp(LimitedBody())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "In IsDominating, toSet denotes the coercion from Finset to Set. "
                    + "Every vertex outside D must have a neighbor in D. Each vertex in D "
                    + "has at most one neighbor outside D."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("tepeh-one-limited-number"),
                DeclarationHandle.Create(Prefix + "gamma"),
                H("The 1-limited domination number"),
                StatementSource.FromAuthor(Disp(GammaBody())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The infimum is taken over the natural-number cardinalities of feasible sets. "
                    + "The full vertex set is feasible, so the minimum is attained."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("tepeh-cartesian-limited-domination-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The proposed Cartesian product equality"),
                StatementSource.FromAuthor(Disp(Iff(X("claim"), ClaimBody()))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Problem 14 quantifies over every pair of finite simple connected graphs. "
                    + "In boxProd, one coordinate stays fixed and the other follows an edge "
                    + "in its factor. The proposed equality takes the smaller of the two factor "
                    + "domination numbers multiplied by the other factor's order."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("tepeh-cartesian-limited-domination-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Two identical connected factors give a strict inequality"),
                StatementSource.FromAuthor(Disp(new Formula.Not(X("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Join a clique C of order 11 to the path p₁ through p₁₀ by the single "
                        + "edge from r in C to p₁. Omitting the entire clique leaves a nonbridge "
                        + "clique vertex undominated. Any retained clique vertex can have at most "
                        + "one omitted clique neighbor. Every omitted path vertex other than "
                        + "p₁ needs a retained path neighbor. Choosing such neighbors gives an "
                        + "injection because each retained vertex has at most one omitted neighbor. "
                        + "If t path vertices are omitted, then t ≤ (10 − t) + 1, so t ≤ 5. "
                        + "Every feasible set has at least 15 vertices. The complement of "
                        + "{r, p₁, p₄, p₅, p₈, p₉} is feasible with 15 vertices.")),
                    Paragraph(Text(
                        "Put F = {p₃, p₆, p₇, p₁₀}. In the Cartesian square omit the disjoint "
                        + "rectangles F × V(G) and C × F. In F × V(G), moving the first coordinate "
                        + "to a path neighbor outside F reaches the retained set. In C × F, "
                        + "moving the second coordinate to a path neighbor outside F does the same. "
                        + "From a retained point with first coordinate in C, only a second-coordinate "
                        + "move can reach an omitted point. From a retained point with first coordinate "
                        + "on the path, only a first-coordinate move can reach an omitted point. "
                        + "Each vertex outside F has at most one neighbor in F. A bridge move in "
                        + "the first coordinate can reach C × F from p₁ when the second coordinate "
                        + "is in F. The vertex p₁ has no neighbor in F.")),
                    Paragraph(Text(
                        "The rectangles remove 4 × 21 + 11 × 4 vertices. The resulting "
                        + "1-limited dominating set has 313 vertices. The product minimum is "
                        + "at most 313, strictly below the proposed value 15 × 21 = 315."))),
                DescribeRole.Theorem)),
        []));

    private static Formula X(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Typed(name, type), Comma, Sp, body);
    private static Formula ExistsOf(string name, Formula type, Formula body) =>
        Seq(F.Exists, Sp, Typed(name, type), Comma, Sp, body);
    private static Formula Typed(string name, Formula type) =>
        Parenthesized(Seq(X(name), Colon, Sp, type));
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Eq(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Iff(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Iff, Parenthesized(b));
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Mul(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Instance(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Comma, Sp, body);

    private static Formula TypeName(string name) =>
        new Formula.NamedConstant(FormulaIdentifier.Create(name));

    private static Formula LimitedBody()
    {
        var v = X("V");
        var g = X("G");
        var d = X("D");
        var u = X("u");
        var cap = new Formula.Relation(
            Call("card", Call("sdiff", Call("neighborFinset", g, u), d)),
            FormulaRelationOperator.LessThanOrEqual, D(1));
        var member = new Formula.Relation(u, FormulaRelationOperator.MemberOf, d);
        var property = Iff(Call("IsOneLimitedDominating", g, d),
            And(Call("IsDominating", g, Call("toSet", d)),
                Parenthesized(All("u", v, Imp(member, cap)))));
        return All("V", TypeName("Type"), Instance(Call("Fintype", v),
            All("G", Call("SimpleGraph", v), All("D", Call("Finset", v), property))));
    }

    private static Formula GammaBody()
    {
        var v = X("V");
        var g = X("G");
        var d = X("D");
        var n = X("n");
        var feasible = ExistsOf("D", Call("Finset", v),
            And(Call("IsOneLimitedDominating", g, d), Eq(Call("card", d), n)));
        var sizes = Seq(OpenBrace, n, Colon, Sp, TypeName("Nat"), Sp, Mid, Sp, feasible, CloseBrace);
        return All("V", TypeName("Type"), Instance(Call("Fintype", v),
            All("G", Call("SimpleGraph", v), Eq(Call("gamma", g), Call("sInf", sizes)))));
    }

    private static Formula ClaimBody()
    {
        var v = X("V");
        var w = X("W");
        var g = X("G");
        var h = X("H");
        var type = TypeName("Type");
        var value = Eq(Call("gamma", Call("boxProd", g, h)),
            Call("min", Mul(Call("gamma", g), Call("FintypeCard", w)),
                Mul(Call("gamma", h), Call("FintypeCard", v))));
        var graphs = All("G", Call("SimpleGraph", v), All("H", Call("SimpleGraph", w),
            Imp(Call("Connected", g), Imp(Call("Connected", h), value))));
        return All("V", type, All("W", type, Instance(Call("Fintype", v),
            Instance(Call("Fintype", w), graphs))));
    }
}
