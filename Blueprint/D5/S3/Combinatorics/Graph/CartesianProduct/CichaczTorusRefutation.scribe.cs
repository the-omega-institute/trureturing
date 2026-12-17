using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using FormulaDsl = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CartesianProduct;

internal sealed class CichaczTorusRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CartesianProduct/CichaczTorusRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/AdjacencyProduct/cichaczdyrlagafroncek2020distancemagic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Labeling the Cartesian product of cycles of lengths 3 and 24 in a group of exponent 6 with constant open-neighborhood sums forces two distinct vertices to have equal labels.",
        H("A counterexample to the group distance magic criterion"),
        Blocks(
            Definition("factor", "The cycle-length factor", "cycleFactor", FactorBody(),
                "Section 3 defines f(s) as s/4 for multiples of four, s/2 for lengths congruent to two modulo four, and s for odd lengths."),
            Definition("labeling", "Group distance magic labeling", "hasMagicLabeling", LabelingBody(),
                "A labeling is a bijection from the product vertex set to the additive group G. The cycle graphs use indices modulo their lengths. The Cartesian product changes one coordinate along an edge and keeps the other fixed. The sum runs over the actual open neighborhood of each vertex and has the same value c at every vertex."),
            Definition("claim", "Conjecture 4.1", "claim", Iff(FormulaDsl.Id("claim"), ClaimBody()),
                "The conjecture takes all natural cycle lengths at least three and every finite abelian group G of order mn with mn even. The number r is the exponent of G. The asserted biconditional places existence of a group distance magic labeling on the left and the numerical threshold on the right."),
            Describe.Lean(
                DescribeId.Create("cichacz-torus-result"), DeclarationHandle.Create(Prefix + "result"),
                H("The criterion fails for cycles of lengths 3 and 24"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Par(ClaimBody())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Take m = 3, n = 24 and G = ZMod 6 × ZMod 6 × ZMod 2. The group has order 72 and exponent 6. The three inputs to the minimum are 3, 6 and 3, so the bound is 36 and the least common multiple is 24.")),
                    Paragraph(Text("Write L(i,j) for a label and P(i,j) for L(i,j) + L(i+1,j+1). The open neighborhood of (i,j) consists of the two distinct horizontal and two distinct vertical neighbors. Comparing the weights at (i,j+1) and (i−1,j+2) cancels the labels at (i−1,j+1) and (i,j+2). This gives P(i,j) = P(i−2,j+2). Three iterations restore the first coordinate and add six to the second.")),
                    Paragraph(Text("Along the diagonal put a(t) = L(t mod 3,t mod 24) and b(t) = a(t) + a(t+1). Then b has period six. Alternating the six adjacent pair sums gives a(t+6) − a(t). Its value is the same in each block of six steps. Adding six such blocks gives zero because six annihilates every group element. Hence a(36) = a(0), although the vertices (0,12) and (0,0) are distinct. This contradicts injectivity for every choice of the common weight."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cichacz-dyrlaga-froncek-2019-torus-distance-magic-conjecture-4-1"),
                    ResolutionKind.Refuted))),
        []));

    private static DocumentBlock Definition(string id, string title, string name, Formula formula, string text) =>
        Describe.Lean(DescribeId.Create("cichacz-torus-" + id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(text))), DescribeRole.Definition);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula ExistsOf(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);

    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula Nat() => Seq(Mathbb, Grp(FormulaDsl.Id("N")));
    private static Formula Instance(Formula type) => Seq(OpenBracket, type, CloseBracket, Sp);

    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula Iff(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, Par(right));

    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);

    private static Formula Mul(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);

    private static Formula Word(string name) => Seq(Operatorname, Grp(FormulaDsl.Id(name)));
    private static Formula If(Formula condition, Formula yes, Formula no) =>
        Seq(Word("if"), Sp, Par(condition), Sp, Word("then"), Sp, yes, Sp, Word("else"), Sp, no);

    private static Formula FactorBody()
    {
        var s = FormulaDsl.Id("s");
        var residue = Call("mod", s, D(4));
        return All("s", Nat(), Eq(Call("cycleFactor", s),
            If(Eq(residue, D(0)), Call("div", s, D(4)),
                If(Eq(residue, D(2)), Call("div", s, D(2)), s))));
    }

    private static Formula LabelingBody()
    {
        var m = FormulaDsl.Id("m");
        var n = FormulaDsl.Id("n");
        var group = FormulaDsl.Id("G");
        var vertices = Seq(Call("Fin", m), Sp, Times, Sp, Call("Fin", n));
        var graph = Call("boxProd", Call("cycleGraph", m), Call("cycleGraph", n));
        var v = FormulaDsl.Id("v");
        var u = FormulaDsl.Id("u");
        var neighbors = new Formula.Relation(u, FormulaRelationOperator.MemberOf, Call("neighborFinset", graph, v));
        var sum = Seq(new Formula.Subscript(FormulaDsl.Sum, neighbors), Sp, Call("L", u));
        var weights = All("v", vertices, Eq(sum, FormulaDsl.Id("c")));
        var labeling = ExistsOf("L", Call("Equiv", vertices, group), ExistsOf("c", group, weights));
        return All("m", Nat(), All("n", Nat(), All("G", FormulaDsl.Id("Type"),
            Seq(Instance(Call("AddCommGroup", group)), Iff(Call("hasMagicLabeling", m, n, group), labeling)))));
    }

    private static Formula ClaimBody()
    {
        var m = FormulaDsl.Id("m");
        var n = FormulaDsl.Id("n");
        var r = FormulaDsl.Id("r");
        var group = FormulaDsl.Id("G");
        var size = Mul(m, n);
        var minimum = Call("min", Call("cycleFactor", m),
            Call("min", Call("cycleFactor", n), Call("gcd", m, n)));
        var comparison = Le(Call("lcm", m, n), Mul(Mul(D(2), r), minimum));
        var criterion = Iff(Call("hasMagicLabeling", m, n, group), comparison);
        var withExponent = All("r", Nat(), Imp(Eq(Call("exponent", group), r), Par(criterion)));
        var withGroup = All("G", FormulaDsl.Id("Type"),
            Seq(Instance(Call("AddCommGroup", group)), Instance(Call("Fintype", group)),
                Imp(Eq(Call("FintypeCard", group), size), Imp(Call("Even", size), Par(withExponent)))));
        return All("m", Nat(), All("n", Nat(), Imp(Le(D(3), m), Imp(Le(D(3), n), Par(withGroup)))));
    }
}
