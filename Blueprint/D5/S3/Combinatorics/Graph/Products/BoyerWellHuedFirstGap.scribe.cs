using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Products;

internal sealed class BoyerWellHuedFirstGapDocument : IScribeDocumentDefinition
{
    private const string Result = "D5/S3/Combinatorics/Graph/Products/BoyerWellHuedFirstGap.result";
    private const string Slug = "boyer-kuenzel-lyle-pellico-2025-well-hued-first-gap";
    private static readonly LibraryNoteRef Question =
        LibraryNoteRef.Create("D5/L/GraphInvariants/boyerkuenzellylepellico2025wellhued");
    private static readonly LibraryNoteRef Corona =
        LibraryNoteRef.Create("D5/L/GraphInvariants/goddardkuenzelmelville2022wellhued");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Connected well-hued graphs realize every first gap in the range asked for by Boyer, Kuenzel, Lyle and Pellico.",
        H("Connected well-hued graphs with prescribed first gap"),
        Blocks(Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Result),
            H("Existence for every prescribed first gap"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(Question, Corona),
            Blocks(
                Paragraph(Text(
                    "This answers the existence question at the end of Section 5 of arXiv:2506.04993v1. " +
                    "The natural numbers a and j stand for the independence number and the first gap. " +
                    "The inequality j + 2 <= a expresses the upper bound in the question without truncated subtraction. " +
                    "F is the finite vertex enumeration. The induced graph uses the set underlying the finset, " +
                    "and Maximal uses the inclusion order on vertex finsets. A maximal set exists for each positive k.")),
                Paragraph(Text(
                    "Set m = a - j + 2 and r = j - 2. Attach r pendant vertices to a distinguished vertex of " +
                    "the m-clique, then give every base vertex a private leaf. Each vertex reaches the " +
                    "distinguished vertex, and the m + r = a base vertices and their leaves give order 2a. " +
                    "The rules for maximal independent sets and pendant extensions in coronas are stated by " +
                    "Goddard, Kuenzel and Melville, Section 3.2 of Well-hued graphs, DOI 10.1016/j.dam.2022.06.010. " +
                    "The result applies those rules directly to this particular base graph.")),
                Paragraph(Text(
                    "At k = 1 an independent set contains at most one member of each private-leaf pair. " +
                    "If it misses a pair, its private leaf can be inserted, so maximality gives exactly a vertices. " +
                    "At k >= 2 a chosen set is colorable exactly when it contains at most k clique vertices. " +
                    "Inject the chosen clique vertices into the k colors, give each base pendant a color " +
                    "different from the distinguished vertex, and then give each private leaf a color " +
                    "different from its base vertex. This constructs a fresh coloring on each chosen set.")),
                Paragraph(Text(
                    "Maximality therefore forces every nonclique vertex and exactly min(k,m) clique vertices. " +
                    "The common order for k >= 2 is a + r + min(k,m), giving a + j at k = 2. " +
                    "The family of colorable vertex sets is finite and contains the empty set, so it has a maximal member."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(ProblemSlugRef.Create(Slug), ResolutionKind.Proved))), []));

    private static Formula Statement()
    {
        var a = F.Id("a");
        var j = F.Id("j");
        var k = F.Id("k");
        var v = F.Id("V");
        var f = F.Id("F");
        var g = F.Id("G");
        var order = F.Id("order");
        var s = F.Id("S");
        var t = F.Id("T");
        var nat = F.Id("Nat");
        var vertexSets = Call("Finset", v);
        var induced = Call("induce", g, Seq(Open, t, Colon, Sp, Call("Set", v), Close));
        var colorable = Call("Colorable", induced, k);
        var predicate = Seq(Open, LambdaLower, Sp, t, Colon, Sp, vertexSets, Sp, Mapsto, Sp, colorable, Close);
        var maximal = Call("Maximal", predicate, s);
        var commonOrder = And(
            Some("S", vertexSets, maximal),
            All("S", vertexSets, Imp(maximal, Eq(Call("card", s), Apply(order, k)))));
        var profile = And(Eq(Apply(order, D(1)), a),
            And(Eq(Apply(order, D(2)), Add(a, j)),
                All("k", nat, Imp(Le(D(1), k), commonOrder))));
        var witness = Some("V", F.Id("Type"),
            Some("F", Call("Fintype", v),
                Some("G", Call("SimpleGraph", v),
                    Some("order", new Formula.TypeArrow(nat, nat),
                        And(Eq(Call("card", v, f), Bin(D(2), FormulaBinaryOperator.Multiply, a)),
                            And(Call("Connected", g), profile))))));
        return All("a", nat, All("j", nat, Imp(Le(D(4), j), Imp(Le(Add(j, D(2)), a), witness))));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Apply(Formula f, Formula x) => new Formula.Apply(f, [x]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Bin(Formula a, FormulaBinaryOperator op, Formula b) => new Formula.Binary(a, op, b);
    private static Formula Add(Formula a, Formula b) => Bin(a, FormulaBinaryOperator.Add, b);
}
