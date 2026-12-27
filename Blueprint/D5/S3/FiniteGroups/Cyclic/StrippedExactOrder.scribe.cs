using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.Cyclic;

internal sealed class StrippedExactOrderDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/Cyclic/StrippedExactOrder";

    public DocumentDefinition Create()
    {
        Formula k = F.Id("k");
        Formula m = F.Id("m");
        Formula p = F.Id("p");
        Formula s = F.Id("s");
        Formula x = F.Id("x");
        Formula order = C("ord", x, s, m);
        Formula given = And(Lt(D(0), m), Eq(Pow(x, m), D(1)));
        Formula exact = All(k, Same(Eq(Pow(x, k), D(1)), C("divides", order, k)));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Stripping prime factors from an exponent m with x^m = 1 computes the exact order of x.",
            H("The exact order of an element by stripping prime factors"),
            Blocks(
                Paragraph(Text("The element x belongs to a monoid, which need not be commutative. Elements are compared by an equivalence relation that products respect, written = here, and a test decides whether an element is equal to one. The letters k, m and p stand for natural numbers, and s is a finite list of natural numbers.")),
                Paragraph(Text("The number ord(x, s, m) is computed as follows. For each number of the list s in turn, the exponent, which starts with m, is divided by that number as long as the quotient is exact and the power of x with the new exponent is still one. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("stripped-exponent-is-order", "stripped_exponent_is_order", "The stripped exponent is the exact order",
                    All(Vars(x, s, m), If(And(given, All(p, If(And(C("prime", p), C("divides", p, m)), C("mem", p, s)))),
                        And(Lt(D(0), order), C("divides", order, m), Eq(Pow(x, order), D(1)), exact))),
                    "The list must contain every prime divisor of m. Repetitions and other numbers in the list do no harm.",
                    "This is Omega.ExactOrder.orderBy_exact."),
                Law("stripped-exponent-is-order-iff", "stripped_exponent_is_order_iff", "Which primes the list must contain",
                    All(Vars(x, s, m), If(And(given, All(p, If(C("mem", p, s), C("prime", p)))),
                        Same(exact, All(p, If(And(C("prime", p), Some(k, And(Eq(m, Times(p, k)), Eq(Pow(x, k), D(1))))), C("mem", p, s)))))),
                    "Here all entries of the list are prime. Only the primes p are needed for which p divides m and x^(m/p) = 1.",
                    "This is Omega.ExactOrder.orderBy_exact_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula left, Formula right) => new Formula.Power(left, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
