using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs;

internal sealed class FixedPointKernelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/FixedPointKernel.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a doubly transitive action of G on a finite set of at least two points, a finite connection set "
        + "in G × G gives a nonzero outgoing Cayley adjacency kernel if it is invariant under diagonal "
        + "conjugation and the first coordinate of each connection fixes exactly one point.",
        H("A Cayley adjacency kernel from unique fixed points"),
        Blocks(
            Describe.Lean(DescribeId.Create("cayley-fixed-point-adjacency"),
                DeclarationHandle.Create(Prefix + "adjacency"), H("Outgoing adjacency"),
                StatementSource.FromAuthor(Disp(Adjacency())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sum ranges over the subtype of the finite set C. "
                    + "Each element c contributes f(cu) at vertex u exactly once."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cayley-fixed-point-kernel"),
                DeclarationHandle.Create(Prefix + "cayleyKernel_of_uniqueFixedPoint"),
                H("A nonzero kernel vector"), StatementSource.FromAuthor(Disp(Result())),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Let G act doubly transitively on a finite type X with at least two elements. "
                        + "The connection set C is a finite subset of G × G, stable under conjugation by (g,g) "
                        + "for every g in G. Every first coordinate of a connection fixes exactly one point of X.")),
                    Paragraph(Text("For x and y in X, count the connections c for which the action of the first "
                        + "component sends x to y. Conjugation stability and double transitivity make the diagonal "
                        + "entries equal and the off-diagonal entries equal. The trace is |C| because each "
                        + "summand fixes one point, and each row also sums to |C|. Since |X| exceeds one, "
                        + "these equalities force every entry to have the same value.")),
                    Paragraph(Text("Fix distinct a and b in X. Pull back the difference of their point "
                        + "indicators along the orbit map u ↦ u₁ • a. At the identity it takes the value 1. "
                        + "At every vertex its outgoing sum is the difference of two equal entries of the count matrix."))),
                DescribeRole.Theorem)),
        []));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula ExistsF(Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("f"), type, body);
    private static Formula Inst(Formula type) => Seq(OpenBracket, type, CloseBracket, Sp);
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula Product(Formula group) => Seq(group, Sp, Times, Sp, group);
    private static Formula Complex() => Seq(Mathbb, Grp(F.Id("C")));
    private static Formula FType(Formula group) => new Formula.TypeArrow(Product(group), Complex());
    private static Formula Adj(Formula c, Formula f, Formula u) => Call("adjacency", c, f, u);

    private static Formula Adjacency()
    {
        var g = F.Id("G");
        var c = F.Id("C");
        var f = F.Id("f");
        var u = F.Id("u");
        var sum = Seq(F.Sum, Underscore, Grp(F.Id("c"), Colon, c),
            Sp, Call("f", Call("mul", F.Id("c"), u)));
        var equation = All("f", FType(g), All("u", Product(g), Seq(Adj(c, f, u), Sp, Eq, Sp, sum)));
        return All("G", F.Id("Type"), Seq(Inst(Call("Group", g)),
            All("C", Call("Set", Product(g)), Seq(Inst(Call("Finite", c)), equation))));
    }

    private static Formula Result()
    {
        var g = F.Id("G");
        var x = F.Id("X");
        var c = F.Id("C");
        var f = F.Id("f");
        var element = F.Id("c");
        var conjugate = Call("conj", Seq(Open, F.Id("g"), Comma, F.Id("g"), Close), element);
        var stability = All("g", g, All("c", Product(g),
            new Formula.Logic(Seq(element, Sp, InMacro, Sp, c), FormulaLogicOperator.Iff,
                Seq(conjugate, Sp, InMacro, Sp, c))));
        var fixedPoint = All("c", c, Seq(F.Exists, Bang, Sp, F.Id("x"), Colon, x, Comma, Sp,
            Call("smul", Call("fst", Call("val", element)), F.Id("x")), Sp, Eq, Sp, F.Id("x")));
        var conclusion = ExistsF(FType(g), Seq(f, Sp, Neq, Sp, D(0), Sp, Land, Sp,
            Par(All("u", Product(g), Seq(Adj(c, f, F.Id("u")), Sp, Eq, Sp, D(0))))));
        return All("G", F.Id("Type"), All("X", F.Id("Type"), Seq(
            Inst(Call("Group", g)), Inst(Call("MulAction", g, x)), Inst(Call("Fintype", x)),
            Inst(Call("Nontrivial", x)), Inst(Call("IsMultiplyPretransitive", g, x, D(2))),
            All("C", Call("Set", Product(g)), Seq(Inst(Call("Finite", c)),
                Par(stability), Sp, Rightarrow, Sp, Par(fixedPoint), Sp, Rightarrow, Sp, conclusion)))));
    }
}
