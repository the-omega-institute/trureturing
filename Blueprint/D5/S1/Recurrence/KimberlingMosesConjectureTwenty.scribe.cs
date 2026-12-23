using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence;

internal sealed class KimberlingMosesConjectureTwentyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/KimberlingMosesConjectureTwenty.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/kimberlingmoses2021advancedsubscripts");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A complementary recurrence has a unique solution below the conjectured offset threshold.",
        H("Kimberling–Moses Conjecture 20"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("kimberling-moses-conjecture-twenty-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The printed uniqueness criterion"),
                StatementSource.FromAuthor(Disp(Logic(F.Id("claim"), FormulaLogicOperator.Iff,
                    Group(ClaimBody())))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Section 6, equation (17) on printed page 15 and Conjecture 20 on "
                        + "printed page 17. Indices are zero-based. The natural index shift k has "
                        + "the lower bound 1 and is read as an integer in the offset bound.")),
                    Paragraph(Text("Write P for the type of ordered pairs of functions from "
                        + "the natural numbers to the natural numbers. For p = (a, b) in P, "
                        + "Solution(u, v, k, c, p) requires all of the following conditions.")),
                    new DocumentBlock.DisplayFormula(Disp(PositiveValues())),
                    new DocumentBlock.DisplayFormula(Disp(IncreasingSequences())),
                    new DocumentBlock.DisplayFormula(Disp(DisjointRanges())),
                    new DocumentBlock.DisplayFormula(Disp(CoversPositiveIntegers())),
                    Paragraph(Text("The initial value is b(0) = 1. The recurrence is an integer "
                        + "equality with the natural sequence values cast to integers.")),
                    new DocumentBlock.DisplayFormula(Disp(Recurrence()))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("kimberling-moses-conjecture-twenty-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Refutation"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Group(ClaimBody())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("At u = v = k = 1 and c = −2, the printed lower bound is 0. "
                        + "The solution has a(n) = 3n + 2, b(2j) = 3j + 1 and b(2j + 1) = 3j + 3. "
                        + "The ranges partition the positive integers by residues modulo 3, "
                        + "and the recurrence holds at both parities.")),
                    Paragraph(Text("In any solution at these parameters, a(0) = b(1) − 1. "
                        + "Disjointness rules out b(1) = 2, and b(1) ≥ 4 leaves 2 outside both ranges. "
                        + "Thus a(0) = 2 and b(1) = 3. At each n ≥ 1 the recurrence gives "
                        + "a(n) > b(n + 1). Strict increase and complementarity force b(n + 1) "
                        + "to be the first integer above b(n) outside the preceding a-values. "
                        + "The recurrence then determines a(n). This gives equality of both "
                        + "sequences with the displayed solution at every index."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kimberling-moses-conjecture-20"),
                    ResolutionKind.Refuted)))));

    private static Formula ClaimBody()
    {
        var u = F.Id("u");
        var v = F.Id("v");
        var c = F.Id("c");
        var k = F.Id("k");
        var p = F.Id("p");
        var q = F.Id("q");
        var pairs = F.Id("P");
        var unique = Bind(FormulaQuantifier.Exists, [Bound("p", pairs)],
            Logic(Call("Solution", u, v, k, c, p), FormulaLogicOperator.And,
                Group(Bind(FormulaQuantifier.ForAll, [Bound("q", pairs)],
                    Logic(Call("Solution", u, v, k, c, q), FormulaLogicOperator.Implies,
                        Equal(q, p))))));
        var threshold = Seq(D(2), Minus, u, Minus, v, Plus, Cast(k), Minus, v, Sp, Cast(k));
        return Bind(FormulaQuantifier.ForAll,
            [Bound("u", Integers()), Bound("v", Integers()), Bound("c", Integers()), Bound("k", Naturals())],
            Logic(Leq(D(1), u), FormulaLogicOperator.Implies,
                Logic(Leq(u, v), FormulaLogicOperator.Implies,
                    Logic(Leq(D(1), k), FormulaLogicOperator.Implies,
                        Group(Logic(Group(unique), FormulaLogicOperator.Iff, Leq(threshold, c)))))));
    }

    private static Formula PositiveValues()
    {
        var n = F.Id("n");
        return Bind(FormulaQuantifier.ForAll, [Bound("n", Naturals())],
            Logic(Less(D(0), Call("a", n)), FormulaLogicOperator.And, Less(D(0), Call("b", n))));
    }

    private static Formula IncreasingSequences()
    {
        var i = F.Id("i");
        var j = F.Id("j");
        return Bind(FormulaQuantifier.ForAll, [Bound("i", Naturals()), Bound("j", Naturals())],
            Logic(Less(i, j), FormulaLogicOperator.Implies,
                Group(Logic(Less(Call("a", i), Call("a", j)), FormulaLogicOperator.And,
                    Less(Call("b", i), Call("b", j))))));
    }

    private static Formula DisjointRanges() =>
        Bind(FormulaQuantifier.ForAll, [Bound("i", Naturals()), Bound("j", Naturals())],
            Seq(Call("a", F.Id("i")), Sp, Neq, Sp, Call("b", F.Id("j"))));

    private static Formula CoversPositiveIntegers()
    {
        var x = F.Id("x");
        return Bind(FormulaQuantifier.ForAll, [Bound("x", Naturals())],
            Logic(Less(D(0), x), FormulaLogicOperator.Implies,
                Group(Logic(
                    Group(Bind(FormulaQuantifier.Exists, [Bound("i", Naturals())],
                        Equal(Call("a", F.Id("i")), x))), FormulaLogicOperator.Or,
                    Group(Bind(FormulaQuantifier.Exists, [Bound("j", Naturals())],
                        Equal(Call("b", F.Id("j")), x)))))));
    }

    private static Formula Recurrence()
    {
        var n = F.Id("n");
        return Bind(FormulaQuantifier.ForAll, [Bound("n", Naturals())],
            Equal(Cast(Call("a", n)),
                Seq(F.Id("u"), Sp, Cast(Call("b", n)), Plus, F.Id("v"), Sp,
                    Cast(Call("b", Seq(n, Plus, F.Id("k")))), Plus, F.Id("c"))));
    }

    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Integers() => Seq(Mathbb, Grp(F.Id("Z")));
    private static Formula Group(Formula expression) => Seq(Open, expression, Close);
    private static Formula Cast(Formula expression) => Group(Seq(expression, Colon, Sp, Integers()));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula.BoundVariable Bound(string name, Formula domain) =>
        new(FormulaIdentifier.Create(name), domain);
    private static Formula Bind(FormulaQuantifier quantifier, Formula.BoundVariable[] variables, Formula body) =>
        new Formula.BindMany(quantifier, [.. variables], body);
    private static Formula Logic(Formula left, FormulaLogicOperator operation, Formula right) =>
        new Formula.Logic(left, operation, right);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Leq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
}
