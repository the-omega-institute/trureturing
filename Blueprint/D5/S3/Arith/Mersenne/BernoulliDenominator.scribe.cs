using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Mersenne;

internal sealed class BernoulliDenominatorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The denominator of the Bernoulli number with index n always divides 2(2^n - 1). Three times "
            + "the denominator divides it exactly when six divides n, equals it exactly for n = 6 and "
            + "n = 12, and exceeds it exactly for n = 0, 1, 2 and 4.",
        H("Bernoulli Denominators and Mersenne Numbers"),
        Blocks(Describe.Lean(
            DescribeId.Create("bernoulli-denominator-twice-mersenne"),
            DeclarationHandle.Create(
                "D5/S3/Arith/Mersenne/BernoulliDenominator.bernoulli_den_dvd_twice_mersenne"),
            H("Divisibility, equality and order against twice a Mersenne number"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Here den is the reduced positive denominator of the rational Bernoulli number, with "
                        + "B_1 = -1/2. For even n the number 2(2^n - 1) is divisible by three, and with "
                        + "A = 2(2^n - 1)/3 the last three clauses compare den with the integer A: den divides A "
                        + "exactly when six divides n, equals A exactly for n = 6 and n = 12, and exceeds A exactly "
                        + "for n = 0, 2 and 4. For odd n the number 2(2^n - 1) leaves remainder two on division by "
                        + "three, so there is no such integer; the denominator is two for n = 1 and one for odd n "
                        + "at least three, and the clauses hold directly.")),
                Paragraph(Text(
                    "Let n be even and positive. By the frozen denominator formula, which is the von "
                        + "Staudt-Clausen theorem, the denominator is the product of the primes p for which p - 1 "
                        + "divides n. Two divides 2(2^n - 1), and by Fermat every odd prime of the product divides "
                        + "2^n - 1. The primes are distinct, so the denominator divides 2(2^n - 1) = 3A. Every prime "
                        + "of the product other than three therefore divides A. The prime three always belongs to "
                        + "the product, and it divides A exactly when nine divides 2^n - 1, which holds exactly "
                        + "when six divides n.")),
                Paragraph(Text(
                    "For equality and order put n = 2m. The odd primes of the product have the form 2e + 1 "
                        + "with e a divisor of m. Pairing e with m/e gives (2e + 1)(2m/e + 1) at most 6m + 3, so "
                        + "the denominator is at most 2(6m + 3)^s, where s counts the divisors e of m with e^2 at "
                        + "most m. For every m at least seven this is less than A: the inequality s at most the "
                        + "square root of m suffices except at m = 9, where s = 2 gives it directly. For "
                        + "n = 2, 4, 6, 8, 10, 12 the denominators are 6, 30, 42, 30, 66, 2730 and the values of A "
                        + "are 2, 10, 42, 170, 682, 2730, which settles the remaining cases."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        Formula n = F.Id("n");
        Formula denominator = Seq(
            Operatorname, Grp(F.Id("den")), Open, new Formula.Subscript(F.Id("B"), n), Close);
        Formula tripled = Seq(D(3), denominator);
        Formula twiceMersenne = Seq(D(2), Parenthesized(new Formula.Binary(
            new Formula.Power(D(2), n), FormulaBinaryOperator.Subtract, D(1))));
        return Disp(new Formula.Bind(
            FormulaQuantifier.ForAll,
            FormulaIdentifier.Create("n"),
            Naturals(),
            And(
                Divides(denominator, twiceMersenne),
                Iff(Divides(tripled, twiceMersenne), Divides(D(6), n)),
                Iff(Equal(tripled, twiceMersenne), Or(Equal(n, D(6)), Equal(n, D(1, 2)))),
                Iff(
                    new Formula.Relation(
                        twiceMersenne, FormulaRelationOperator.LessThan, tripled),
                    Or(Equal(n, D(0)),
                        Or(Equal(n, D(1)), Or(Equal(n, D(2)), Equal(n, D(4)))))))));
    }

    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);

    private static Formula Iff(Formula left, Formula right) =>
        new Formula.Logic(Parenthesized(left), FormulaLogicOperator.Iff, Parenthesized(right));

    private static Formula Or(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Or, right);

    private static Formula And(params Formula[] clauses)
    {
        Formula result = Parenthesized(clauses[^1]);
        for (int index = clauses.Length - 2; index >= 0; index--)
            result = new Formula.Logic(
                Parenthesized(clauses[index]),
                FormulaLogicOperator.And,
                result);
        return result;
    }

    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula Divides(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Divides, right);
}
