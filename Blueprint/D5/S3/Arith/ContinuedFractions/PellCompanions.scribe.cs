using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ContinuedFractions;

internal sealed class PellCompanionsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/ContinuedFractions/PellCompanions";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a");
        Formula k = F.Id("k");
        Formula n = F.Id("n");
        Formula p = F.Id("p");
        Formula q = F.Id("q");
        Formula nextN = Plus(n, D(1));
        Formula nextK = Plus(k, D(1));
        Formula machine = And(Eq(C("p", D(0)), D(1)), Eq(C("q", D(0)), D(1)), All(k, Eq(C("p", nextK), Plus(C("p", k), Times(D(2), C("q", k))))), All(k, Eq(C("q", nextK), Plus(C("p", k), C("q", k)))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Pell numbers, their companions, the convergents of [1; 2, …, 2], and determinants.",
            H("Pell numbers and their companions"),
            Blocks(
                Paragraph(Text("The Pell numbers P start with P(0) = 0 and P(1) = 1, their companions Q with Q(0) = Q(1) = 1, and both satisfy X(n+2) = 2X(n+1) + X(n). All letters stand for natural numbers; differences are taken in the integers.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("pell-companion-step", "companion_step", "One step of the Pell pair",
                    All(n, And(Eq(C("P", nextN), Plus(C("P", n), C("Q", n))), Eq(C("Q", nextN), Plus(Times(D(2), C("P", n)), C("Q", n))), Eq(C("gcd", C("P", n), C("Q", n)), D(1)))),
                    "The two recurrences of order two thus come from one step on pairs.",
                    "These are Omega.Arithmetic.ContinuedFraction.pell_companion_step and pell_companion_coprime."),
                Law("one-plus-root-two-powers", "one_plus_root_two_powers", "Three descriptions of the same fractions",
                    All(Vars(p, q), If(machine, All(k, And(Eq(C("p", k), C("Q", nextK)), Eq(C("q", k), C("P", nextK)),
                        Eq(C("convergent", C("oneTwos", k)), C("pair", C("p", k), C("q", k))))))),
                    "The hypotheses describe the coefficients of (1 + √2)^(k+1) = p(k) + q(k)√2. The list oneTwos(k) consists of 1 followed by k entries 2, and convergent gives the pair of numerator and denominator of the continued fraction with these coefficients.",
                    "These are Omega.Arithmetic.ContinuedFraction.pell_machine_eq and convergentPair_one_twos_eq."),
                Law("recurrence-determinant", "recurrence_determinant", "The determinant of a recurrence of order two",
                    All(Vars(a, n), Eq(Minus(Times(C("U", Plus(n, D(2))), C("U", n)), Pow(C("U", nextN), D(2))), Pow(Neg(D(1)), nextN))),
                    "Here U is the sequence with U(0) = 0, U(1) = 1 and U(n+2) = aU(n+1) + U(n). For a = 1 these are the Fibonacci numbers, and for a = 2 the Pell numbers.",
                    "This is Omega.Arithmetic.ContinuedFraction.linearRecurrence_determinant."),
                Law("companion-determinants", "companion_determinants", "Two determinants of the Pell pair",
                    All(n, And(Eq(Minus(Times(C("Q", nextN), C("P", n)), Times(C("Q", n), C("P", nextN))), Pow(Neg(D(1)), nextN)),
                        Eq(Minus(Pow(C("Q", n), D(2)), Times(D(2), Pow(C("P", n), D(2)))), Pow(Neg(D(1)), n)))),
                    "The first equation compares neighbouring ratios Q/P. The second is the norm of Q(n) + P(n)√2.",
                    "These are Omega.Arithmetic.ContinuedFraction.pell_companion_cross_determinant and companionPell_norm."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula left, Formula right) => new Formula.Power(left, right);
    private static Formula Neg(Formula body) => new Formula.Negate(body);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
