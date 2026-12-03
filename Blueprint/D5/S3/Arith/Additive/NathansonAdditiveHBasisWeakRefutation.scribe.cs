using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Additive;

internal sealed class NathansonAdditiveHBasisWeakRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Additive/NathansonAdditiveHBasisWeakRefutation.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/nathanson2026hbases");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A negative four-element set covers a longer initial segment than every nonnegative four-element set at h = 8.",
        H("Nathanson's Additive h-Basis Weak Inequality"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("problem-twelve-one"), DeclarationHandle.Create(Prefix + "claim"),
                H("The weak universal inequality"), StatementSource.FromAuthor(ClaimFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Problem 12(1) on printed page 9 uses the weak inequality. The h-fold sumset "
                    + "uses exactly h summands, with repetitions. The hypothesis that 0 belongs to "
                    + "the sumset expresses the domain of the source definition of segmentLength. "
                    + "The maximum in nonnegativeMaximum ranges over finite sets of natural numbers."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("problem-twelve-one-refuted"), DeclarationHandle.Create(Prefix + "result"),
                H("Strict excess at a negative four-set"), StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The requester supplied this four-element signed set in issue 37961. "
                        + "Alter and Barnett, p. 209, report an earlier eleven-element example of Henrici "
                        + "whose pair sums reach 48, compared with 46 for nonnegative generators. "
                        + "Their Table 1 also gives the nonnegative endpoint 89 here. "
                        + "Challis, Table 700, lists the attaining denominations 1, 9 and 14.")),
                    Paragraph(Text(
                        "At h = 8 and k = 4, A = {-4, 1, 13, 14} covers 0 through 99 and misses 100. "
                        + "Translating each generator by 4 translates the eightfold sumset by 32 and gives "
                        + "the nonnegative generators {0, 5, 17, 18}.")),
                    Paragraph(Text(
                        "A nonnegative four-set covering 0 through 90 must be {0, 1, b, c} with "
                        + "2 <= b < c. If b >= 10, it misses 9. Otherwise put t = 10 - b and "
                        + "g = 9 + (b - 1)t. With at most t copies of b and no copies of c the sum is "
                        + "at most 8 + (b - 1)t. With at least t + 1 copies of b it is at least "
                        + "(t + 1)b = g + 1. Thus c > g would make g missing. Since g <= 29, "
                        + "coverage through 90 forces c <= g.")),
                    Paragraph(Text(
                        "The certificate starts with bit zero and extends the sumset once per summand "
                        + "by taking the union of the original bits and their shifts by each nonzero "
                        + "generator. The membership equivalence is proved by induction on the number "
                        + "of summands. Kernel reduction checks that all 148 pairs inside the bound miss "
                        + "some integer at most 90. The set {0, 1, 9, 14} covers 0 through 89. "
                        + "The endpoints are therefore 99 and 89, giving the strict excess in part (1)."))),
                DescribeRole.Theorem))));

    private static Formula ClaimFormula()
    {
        var h = F.Id("h");
        var k = F.Id("k");
        var aSet = F.Id("A");
        var a = F.Id("a");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var integers = Seq(Mathbb, Grp(F.Id("Z")));
        var negative = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("a"),
            integers, new Formula.Logic(Member(a, aSet), FormulaLogicOperator.And,
                new Formula.Relation(a, FormulaRelationOperator.LessThan, D(0))));
        var quantifiedA = Universal("A", Call("Finset", integers), Implies(
            new Formula.Relation(Call("card", aSet), FormulaRelationOperator.Equal, k),
            negative,
            Member(D(0), Call("nsmul", h, aSet)),
            AtMost(Call("segmentLength", h, aSet), Call("nonnegativeMaximum", h, k))));
        return Disp(new Formula.Logic(Parenthesized(F.Id("claim")), FormulaLogicOperator.Iff,
            Parenthesized(Universal("h", naturals, Universal("k", naturals,
                Implies(AtMost(D(2), h), AtMost(D(2), k), quantifiedA))))));
    }

    private static Formula Universal(string variable, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(variable), domain, body);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Member(Formula value, Formula set) => Seq(value, Sp, InMacro, Sp, set);

    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula Implies(params Formula[] clauses)
    {
        Formula result = Parenthesized(clauses[^1]);
        for (var index = clauses.Length - 2; index >= 0; index--)
            result = new Formula.Logic(Parenthesized(clauses[index]), FormulaLogicOperator.Implies, result);
        return result;
    }

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
}
