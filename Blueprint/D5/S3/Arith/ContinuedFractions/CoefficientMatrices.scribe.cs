using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ContinuedFractions;

internal sealed class CoefficientMatricesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/ContinuedFractions/CoefficientMatrices";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a");
        Formula n = F.Id("n");
        Formula s = F.Id("s");
        Formula p = F.Id("p");
        Formula q = F.Id("q");
        Formula nextN = Plus(n, D(1));
        Formula last = Plus(n, D(2));
        Formula start = And(Eq(C("p", D(0)), D(0)), Eq(C("p", D(1)), D(1)), Eq(C("q", D(0)), D(1)), Eq(C("q", D(1)), D(0)));
        Formula steps = All(n, And(Eq(C("p", last), Plus(Times(C("a", n), C("p", nextN)), C("p", n))), Eq(C("q", last), Plus(Times(C("a", n), C("q", nextN)), C("q", n)))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Continuants with integer coefficients are products of two by two integer matrices.",
            H("Continuants as matrix products"),
            Blocks(
                Paragraph(Text("The coefficients are integers of any sign. The matrix M(a) has rows a, 1 and 1, 0, and mat(a, b, c, d) is the matrix with rows a, b and c, d. The letter n stands for a natural number and s for a finite list of integers with length(s) entries.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("prefix-product-of-coefficient-matrices", "prefix_product", "The product of the first coefficient matrices",
                    All(Vars(a, p, q), If(And(start, steps), All(n, And(Eq(C("prefix", a, n), C("mat", C("p", nextN), C("p", n), C("q", nextN), C("q", n))),
                        Eq(C("det", C("prefix", a, n)), Pow(Neg(D(1)), n)))))),
                    "Here a, p and q are sequences of integers, and prefix(a, n) is the product of M(a(0)), …, M(a(n-1)) in this order. The sequences p and q are the numerators and denominators of Euler and Wallis with indices raised by two.",
                    "These are Omega.Arithmetic.ContinuedFraction.prefixProduct_eq and prefixProduct_det."),
                Law("list-product-of-coefficient-matrices", "list_product", "The continuants of a list",
                    All(s, And(Eq(C("continuants", s), C("matrixProduct", s)), Eq(C("det", C("continuants", s)), Pow(Neg(D(1)), C("length", s))))),
                    "The matrix continuants(s) is computed by the recurrence. Its first column holds the last numerator and denominator and its second column the previous ones. The matrix matrixProduct(s) is the product of the matrices M(a) for the entries a of s in order.",
                    "These are Omega.Arithmetic.ContinuedFraction.continuants_eq_matrixProduct and continuants_det."),
                Law("last-continuants-coprime", "list_coprime", "The last numerator and denominator are coprime",
                    All(s, Eq(C("gcd", Abs(C("numerator", s)), Abs(C("denominator", s))), D(1))),
                    "Here numerator(s) and denominator(s) are the entries in the first column of continuants(s).",
                    "This is Omega.Arithmetic.ContinuedFraction.continuants_coprime."))));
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
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula left, Formula right) => new Formula.Power(left, right);
    private static Formula Neg(Formula body) => new Formula.Negate(body);
    private static Formula Abs(Formula body) => new Formula.Absolute(body);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
