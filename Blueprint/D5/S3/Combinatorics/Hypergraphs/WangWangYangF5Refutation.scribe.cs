using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hypergraphs;

internal sealed class WangWangYangF5RefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/wangwangyang2026generalizedtriangle");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A five-vertex star repeated in two color layers refutes Wang, Wang, and Yang's two-colored F5 bound.",
        H("A five-vertex counterexample to the two-colored F5 bound"),
        Blocks(
            Node("copy", "Copies of F5 in exactly two colors", "HasTwoColoredF5", CopyStatement(),
                "The finite types Fin n and Fin p index the vertices and colors. Each layer is a KHypergraph with a finite set of three-element edges. Embedding denotes an injective vertex map, and map applies it to a finite edge. The edges on the five labels 0, 1, 2, 3, 4 correspond to abc, abd, cde. The colors i, j, k select those three edge copies, and their set has cardinality exactly two. The same triple can occur in different layers.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("claim", "The published conjecture", "claim", Iff(F.Id("claim"), ClaimBody()),
                "The Electronic Journal of Combinatorics, Section 5, page 22, Conjecture 23, is Conjecture 5.2 in arXiv v2. The vertex count n is positive and the layer count p is at least two. The sum counts each selected triple once per layer containing it. The two terms are the binomial coefficient and p times the product of the three displayed floors. Natural-number division by three implements those floors.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("result", "The repeated star refutes the conjecture", "result", new Formula.Not(Paren(ClaimBody())),
                "On Fin 5 each of the two layers consists of all triples containing 0. Each of the five vertices occurs, and each layer has six edges. An embedded F5 would have three edges containing 0. By injectivity their common vertex would have a single preimage in all three pattern edges, whose intersection is empty. Thus the repeated star is two-colored F5-free. The two layers contribute twelve edge copies, exceeding both the binomial bound of ten and the floor-product bound of eight. The version restricted to sufficiently large n remains unresolved in the sources inspected.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("wang-wang-yang-2026-two-colored-f5"), ResolutionKind.Refuted)))));

    private static DocumentBlock Node(string id, string title, string declaration, Formula statement,
        string prose, DescribeRole role, AssessedProvenance provenance,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("wang-wang-yang-f5-" + id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(Disp(statement)), provenance,
            Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Paren(Formula a) => Seq(Open, a, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Ex(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, Paren(b));
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(Paren(a), FormulaLogicOperator.Implies, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula FloorThird(Formula a) => new Formula.Floor(new Formula.Fraction(a, D(3)));
    private static Formula Layer(Formula color) => new Formula.Subscript(F.Id("H"), color);
    private static Formula Family(Formula n, Formula p) =>
        new Formula.TypeArrow(Call("Fin", p), Call("KHypergraph", D(3), Call("Fin", n)));

    private static Formula CopyStatement()
    {
        var n = F.Id("n");
        var p = F.Id("p");
        var color = Call("Fin", p);
        var i = F.Id("i");
        var j = F.Id("j");
        var k = F.Id("k");
        var colors = new Formula.SetLiteral([i, j, k]);
        Formula Edge(Formula layer, byte a, byte b, byte c) => new Formula.Relation(
            Call("map", F.Id("f"), new Formula.SetLiteral([D(a), D(b), D(c)])),
            FormulaRelationOperator.MemberOf, Call("edges", Layer(layer)));
        var conditions = And(Eq(new Formula.Absolute(colors), D(2)),
            And(Edge(i, 0, 1, 2), And(Edge(j, 0, 1, 3), Edge(k, 2, 3, 4))));
        var vertices = Call("Embedding", Call("Fin", D(5)), Call("Fin", n));
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        return All("n", nat, All("p", nat, All("H", Family(n, p),
            Iff(Call("HasTwoColoredF5", F.Id("H")),
                Ex("f", vertices, Ex("i", color, Ex("j", color, Ex("k", color, conditions))))))));
    }

    private static Formula ClaimBody()
    {
        var n = F.Id("n");
        var p = F.Id("p");
        var i = F.Id("i");
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var total = Seq(new Formula.Subscript(Sum, Seq(i, Sp, InMacro, Sp, Call("Fin", p))),
            Sp, new Formula.Absolute(Call("edges", Layer(i))));
        var product = Seq(p, Sp, Times, Sp, FloorThird(n), Sp, Times, Sp,
            FloorThird(new Formula.Binary(n, FormulaBinaryOperator.Add, D(1))), Sp, Times, Sp,
            FloorThird(new Formula.Binary(n, FormulaBinaryOperator.Add, D(2))));
        return All("n", nat, All("p", nat, All("H", Family(n, p),
            Imp(new Formula.Relation(D(0), FormulaRelationOperator.LessThan, n),
                Imp(Le(D(2), p), Imp(new Formula.Not(Call("HasTwoColoredF5", F.Id("H"))),
                    Le(total, Call("max", Call("choose", n, D(3)), product))))))));
    }
}
