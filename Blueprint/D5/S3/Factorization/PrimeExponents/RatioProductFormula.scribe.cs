using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.PrimeExponents;

internal sealed class RatioProductFormulaDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Factorization/PrimeExponents/RatioProductFormula";

    public DocumentDefinition Create()
    {
        Formula p = F.Id("p");
        Formula s = F.Id("s");
        Formula x = F.Id("x");
        Formula y = F.Id("y");
        return DocumentDefinition.Create(ScribeNode.Create(
            "For a nonzero rational number the absolute value times the p-adic sizes at all primes is one, and only finitely many sizes differ from one.",
            H("The product formula for rational numbers"),
            Blocks(
                Paragraph(Text("x and y are fractions with an integer numerator and a positive denominator, reduced or not. Two fractions are equivalent when they have the same value. v(p, x) is the exponent of the prime p in the numerator minus its exponent in the denominator, and size(p, x) is the p-adic size of x, an exact fraction. The size of zero is zero.")),
                Law("padic-size-laws", "padic_size_laws", "The p-adic size is a prime power and is multiplicative",
                    All(
                        p,
                        If(
                            C("prime", p),
                            And(
                                All(
                                    x,
                                    If(Not(Similar(x, D(0))), Eq(C("size", p, x), Pow(p, Neg(C("v", p, x)))))),
                                All(Vars(x, y), If(Similar(x, y), Eq(C("size", p, x), C("size", p, y)))),
                                All(
                                    Vars(x, y),
                                    Similar(C("size", p, Times(x, y)), Times(C("size", p, x), C("size", p, y))))))),
                    "The second and the third statement include zero.",
                    "This is Omega.Arithmetic.padicNorm_eq_zpow, Omega.Arithmetic.padicNorm_congr and Omega.Arithmetic.padicNorm_mul."),
                Law("finitely-many-sizes-differ-from-one", "finitely_many_sizes_differ_from_one", "Only finitely many sizes differ from one",
                    All(
                        x,
                        If(
                            Not(Similar(x, D(0))),
                            Some(
                                s,
                                And(
                                    C("distinct", s),
                                    All(
                                        p,
                                        Same(
                                            C("mem", p, s),
                                            And(C("prime", p), Not(Similar(C("size", p, x), D(1)))))))))),
                    "s is a finite list of natural numbers without repetitions.",
                    "This is Omega.Arithmetic.rational_padic_norm_finite_support."),
                Law("product-is-one-iff-list-covers", "product_is_one_iff_list_covers", "The product formula with its exact range",
                    All(
                        Vars(x, s),
                        If(
                            And(Not(Similar(x, D(0))), C("allPrime", s), C("distinct", s)),
                            Same(
                                Similar(Times(C("abs", x), C("product", p, s, C("size", p, x))), D(1)),
                                All(
                                    p,
                                    If(And(C("prime", p), Not(Similar(C("size", p, x), D(1)))), C("mem", p, s)))))),
                    "product(p, s, size(p, x)) is the product of the sizes over the primes p in the list s. The product over all primes has this meaning, because all other factors are one. A list that misses a prime with a size different from one gives a product different from one.",
                    "This is Omega.Arithmetic.rational_padic_product_formula_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Similar(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equivalent, right);
    private static Formula Not(Formula body) => new Formula.Not(body);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
    private static Formula Neg(Formula body) => new Formula.Negate(body);
    private static Formula All(Formula variables, Formula body) =>
        Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) =>
        Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
