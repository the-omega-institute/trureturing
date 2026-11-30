using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Additive;

internal sealed class HooshmandProblem214aDocument : IScribeDocumentDefinition
{
    private const string Result = "D5/S3/Arith/Additive/HooshmandProblem214a.result";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/hooshmand2026infinitesubfactors");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every subset of an infinite group there is a first-covering finite run or a noncovering infinite run.",
        H("Hooshmand's Problem 2.14(a)"),
        Blocks(Describe.Lean(
            DescribeId.Create("hooshmand-214a-result"), DeclarationHandle.Create(Result),
            H("A finite stopping run or a nonmaximal infinite run"),
            StatementSource.FromAuthor(Disp(ResultFormula())), AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "The theorem uses Greedy, Covers, and FiniteRSFA from the formalization of Problem 2.14(b). "
                    + "Section 2.2 permits any first choice and requires each later choice to avoid the earlier right translates of the left difference set. "
                    + "The finite branch stops at the first covering index N and has N + 1 choices, including one choice when N = 0. "
                    + "The infinite branch supplies an injective sequence, a gap at every finite prefix, and failure of full coverage. "
                    + "Maximality of a run means full coverage in §2.2, as illustrated by the two runs in Example 2.11.")),
                Paragraph(Text(
                    "If any legal finite history covers, each earlier prefix misses its next choice, so this history gives a first covering run. "
                    + "In the absence of a finite covering run, append a missed point to each legal prefix and take the last entries of the coherent histories. "
                    + "For a nonempty subset the identity belongs to the difference set, which makes the resulting sequence injective. "
                    + "Drop its first term. If a remaining translate contained the omitted term, inversion in the difference set would put the corresponding later choice in the original first translate. "
                    + "This contradicts its legality. For the empty subset all translates are empty, and an embedding of the naturals supplies the run.")),
                Paragraph(Text(
                    "Either branch excludes the universal premise of Problem 2.14(a). "
                    + "Theorem 2.12(f) requires all runs to be infinite and at least one to be maximal. "
                    + "Example 2.11 exhibits that weaker situation on the integers. "
                    + "The premise of Question 2.15 is the excluded universal premise."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("hooshmand-2026-problem-2-14a"), ResolutionKind.Refuted))),
        []));

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Named(name), [.. args]);
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula Binder(Formula name, Formula type) => Par(Seq(name, Colon, Sp, type));
    private static Formula Instance(string name, Formula group) =>
        Seq(OpenBracket, Call(name, group), CloseBracket);
    private static Formula Bind(Formula quantifier, Formula name, Formula type, Formula body) =>
        Seq(quantifier, Sp, Binder(name, type), Comma, Sp, body);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(Par(left), FormulaLogicOperator.And, Par(right));
    private static Formula Mul(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Negated(Formula value) => Seq(Neg, Sp, Par(value));

    private static Formula ResultFormula()
    {
        var g = F.Id("G");
        var a = F.Id("A");
        var f = F.Id("f");
        var stop = F.Id("N");
        var n = F.Id("n");
        var i = F.Id("i");
        var x = F.Id("x");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var finiteIndices = Call("Fin", new Formula.Binary(stop, FormulaBinaryOperator.Add, D(1)));
        var finite = Bind(Exists, stop, naturals,
            Bind(Exists, f, new Formula.TypeArrow(finiteIndices, g), Call("FiniteRSFA", a, stop, f)));
        var difference = Mul(new Formula.Power(a, Seq(Minus, D(1))), a);
        var choice = new Formula.Apply(f, [i]);
        var translate = Mul(Par(difference), Seq(OpenBrace, choice, CloseBrace));
        var outside = Negated(new Formula.Relation(x, FormulaRelationOperator.MemberOf, translate));
        var earlier = new Formula.Relation(i, FormulaRelationOperator.LessThanOrEqual, n);
        var gap = Bind(Forall, n, naturals, Bind(Exists, x, g,
            Bind(Forall, i, naturals, new Formula.Logic(earlier, FormulaLogicOperator.Implies, outside))));
        var infinite = Bind(Exists, f, new Formula.TypeArrow(naturals, g),
            And(Call("Injective", f), And(Call("Greedy", a, f), And(Negated(Call("Covers", a, f)), gap))));
        var branches = new Formula.Logic(Par(finite), FormulaLogicOperator.Or, Par(infinite));
        return Seq(Forall, Sp, Binder(g, Seq(Named("Type"), Sp, F.Id("u"))), Sp,
            Instance("Group", g), Sp, Instance("Infinite", g), Comma, Sp,
            Bind(Forall, a, Call("Set", g), branches));
    }
}
