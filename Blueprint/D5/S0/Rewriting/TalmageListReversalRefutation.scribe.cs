using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TalmageListReversalRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Rewriting/TalmageListReversalRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Rewriting/talmage2026listreversal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Increasing the maximum from eight to nine can make a list reversible.",
        H("Maximum-Entry Monotonicity in Muniz's List Reversal"),
        Blocks(
            Node("talmage-valid-list", "Valid lists", "Valid", ValidFormula(),
                "A list is valid when its entries are distinct and lie between one and the cap.",
                DescribeRole.Definition),
            Node("talmage-move", "Split and adjacent combine", "Move", MoveFormula(),
                "The notation put(P,L,S) concatenates the prefix P, the list L, and the suffix S. "
                    + "A move uses the same prefix and suffix at both ends and requires both "
                    + "lists valid at the same cap. Validity supplies positivity of the two "
                    + "summands and permits either order when the resulting entries are distinct.",
                DescribeRole.Definition),
            Node("talmage-reversal", "Reversibility at a fixed cap", "Reversible",
                ReversibleFormula(),
                "Reach denotes finite reflexive-transitive closure. The same cap is used at "
                    + "every edge, and reverse reverses the order of the original list.",
                DescribeRole.Definition),
            Node("talmage-maximum-monotonicity", "The maximum-entry conjecture", "claim",
                ClaimFormula(),
                "The positive entry n is present and bounds every entry, so it is the exact "
                    + "original maximum. Distinctness makes that occurrence unique. Replacing it "
                    + "by n+1 leaves both contexts in place and sets the new cap to n+1.",
                DescribeRole.Definition),
            Node("talmage-maximum-monotonicity-refuted", "The conjecture is false", "result",
                Disp(new Formula.Not(F.Id("claim"))),
                "At cap 8 the list [1,2,8,3] has no legal first move. Splits either lack two "
                    + "positive summands or introduce a repeated entry. The first adjacent "
                    + "combine repeats 3, and the other two sums exceed 8. The empty path "
                    + "cannot reach the unequal reverse. At cap 9 the successive lists after "
                    + "[1,2,9,3] are [1,2,4,5,3], [1,6,5,3], [7,5,3], [7,5,2,1], "
                    + "[3,4,5,2,1], and [3,9,2,1]. These six legal moves reach the reverse.",
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("talmage-2026-list-reversal-maximum-monotonicity"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Node(
        string id, string title, string declaration, Formula formula, string prose,
        DescribeRole role, OpenProblemResolutionClaim? resolution = null) => Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Prefix + declaration),
            H(title),
            StatementSource.FromAuthor(formula),
            resolution is null
                ? AssessedProvenance.FromLiterature(Source)
                : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))),
            role,
            resolution);

    private static Formula ValidFormula()
    {
        var n = F.Id("n");
        var l = F.Id("L");
        var x = F.Id("x");
        return Disp(All("n", Nat(), All("L", Lists(),
            Iff(Call("Valid", n, l),
                And(Call("Nodup", l), All("x", Nat(),
                    Implies(Rel(x, FormulaRelationOperator.MemberOf, l),
                        And(Rel(Num(0), FormulaRelationOperator.LessThan, x),
                            Rel(x, FormulaRelationOperator.LessThanOrEqual, n)))))))));
    }

    private static Formula MoveFormula()
    {
        var n = F.Id("n");
        var l = F.Id("L");
        var m = F.Id("M");
        var p = F.Id("P");
        var s = F.Id("S");
        var a = F.Id("a");
        var b = F.Id("b");
        var combined = Call("put", p, List(Add(a, b)), s);
        var split = Call("put", p, List(a, b), s);
        var endpoints = Or(And(Equal(l, combined), Equal(m, split)),
            And(Equal(l, split), Equal(m, combined)));
        var contexts = Bind(FormulaQuantifier.Exists, ["P", "S"], Lists(),
            Bind(FormulaQuantifier.Exists, ["a", "b"], Nat(), endpoints));
        return Disp(All("n", Nat(),
            Bind(FormulaQuantifier.ForAll, ["L", "M"], Lists(),
                Iff(Call("Move", n, l, m),
                    And(Call("Valid", n, l), And(Call("Valid", n, m), contexts))))));
    }

    private static Formula ReversibleFormula()
    {
        var n = F.Id("n");
        var l = F.Id("L");
        return Disp(All("n", Nat(), All("L", Lists(),
            Iff(Call("Reversible", n, l), And(Call("Valid", n, l),
                Call("Reach", Call("Move", n), l, Call("reverse", l)))))));
    }

    private static Formula ClaimFormula()
    {
        var n = F.Id("n");
        var p = F.Id("P");
        var s = F.Id("S");
        var raised = Add(n, Num(1));
        var start = Call("put", p, List(n), s);
        var end = Call("put", p, List(raised), s);
        return Disp(Iff(F.Id("claim"), All("n", Nat(),
            Bind(FormulaQuantifier.ForAll, ["P", "S"], Lists(),
                Implies(Rel(Num(0), FormulaRelationOperator.LessThan, n),
                    Implies(Call("Valid", n, start),
                        Implies(new Formula.Not(Call("Reversible", n, start)),
                            new Formula.Not(Call("Reversible", raised, end)))))))));
    }

    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Lists() => Call("List", Nat());

    private static Formula List(params Formula[] entries) =>
        Seq(OpenBracket, Seq(entries.SelectMany((entry, index) =>
            index == 0 ? new[] { entry } : new[] { Comma, Sp, entry }).ToArray()),
            CloseBracket);

    private static Formula All(string name, Formula domain, Formula body) =>
        Bind(FormulaQuantifier.ForAll, [name], domain, body);

    private static Formula Bind(
        FormulaQuantifier quantifier, string[] names, Formula domain, Formula body) =>
        new Formula.BindMany(quantifier, [.. names.Select(name =>
            new Formula.BoundVariable(FormulaIdentifier.Create(name), domain))], body);

    private static Formula Rel(Formula left, FormulaRelationOperator op, Formula right) =>
        new Formula.Relation(left, op, right);

    private static Formula Iff(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Or(Formula left, Formula right) =>
        new Formula.Logic(Seq(Open, left, Close), FormulaLogicOperator.Or,
            Seq(Open, right, Close));

    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
}
