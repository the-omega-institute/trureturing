using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.PrimeExponents;

internal sealed class PrimePowerDecompositionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Factorization/PrimeExponents/PrimePowerDecomposition";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a");
        Formula b = F.Id("b");
        Formula n = F.Id("n");
        Formula p = F.Id("p");
        Formula s = F.Id("s");
        Formula t = F.Id("t");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Unique factorization of positive natural numbers, and the prime exponents that determine a number and its divisors.",
            H("Unique factorization and prime exponents"),
            Blocks(
                Paragraph(Text("All letters stand for natural numbers, except that s and t are finite lists of natural numbers. v(p, n) is the exponent of the prime p in the positive number n, the number of times n can be divided by p without remainder. The product prod(s) of the empty list is 1.")),
                Law("prime-list-unique-up-to-order", "prime_list_unique_up_to_order", "Every positive number is a product of primes in one way up to order",
                    All(
                        n,
                        If(
                            Lt(D(0), n),
                            Some(
                                s,
                                And(
                                    C("allPrime", s), Eq(C("prod", s), n),
                                    All(
                                        t,
                                        If(And(C("allPrime", t), Eq(C("prod", t), n)), C("rearrangement", t, s))))))),
                    "The entries of a list may repeat. For n = 1 the list is empty.",
                    "This is Omega.Arithmetic.unique_prime_factorization."),
                Law("prime-power-product-iff", "prime_power_product_iff", "The prime powers over a list multiply to the number exactly when the list has all prime divisors",
                    All(
                        Vars(n, s),
                        If(
                            And(Lt(D(0), n), C("allPrime", s), C("distinct", s)),
                            Same(
                                Eq(C("prod", C("powers", s, n)), n),
                                All(p, If(And(C("prime", p), C("divides", p, n)), C("mem", p, s)))))),
                    "powers(s, n) is the list of the numbers p ^ v(p, n) for the entries p of s. Primes in the list that do not divide n contribute the factor 1.",
                    "This is Omega.Arithmetic.prod_powers_valuation_iff."),
                Law("exponents-decide-divisibility", "exponents_decide_divisibility", "Divisibility and equality are read off the exponents",
                    All(
                        Vars(a, b),
                        If(
                            And(Lt(D(0), a), Lt(D(0), b)),
                            And(
                                Same(
                                    C("divides", a, b),
                                    All(p, If(C("prime", p), Le(C("v", p, a), C("v", p, b))))),
                                Same(Eq(a, b), All(p, If(C("prime", p), Eq(C("v", p, a), C("v", p, b)))))))),
                    "This is Omega.Arithmetic.dvd_iff_valuation_le and Omega.Arithmetic.eq_iff_valuation_eq."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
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
