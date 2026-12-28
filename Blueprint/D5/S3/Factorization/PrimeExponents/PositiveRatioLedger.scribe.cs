using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.PrimeExponents;

internal sealed class PositiveRatioLedgerDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Factorization/PrimeExponents/PositiveRatioLedger";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a");
        Formula b = F.Id("b");
        Formula e = F.Id("e");
        Formula ledgers = F.Id("ledgers");
        Formula N = F.Id("N");
        Formula n = F.Id("n");
        Formula p = F.Id("p");
        Formula positiveRatios = F.Id("positiveRatios");
        Formula s = F.Id("s");
        Formula value = F.Id("value");
        Formula x = F.Id("x");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Finitely supported integer exponents at the primes form a group isomorphic to the positive rational numbers; integrality and denominators are read off the exponents.",
            H("Prime exponents of positive rational numbers"),
            Blocks(
                Paragraph(Text("A ledger gives every prime an integer exponent, and from some bound on all exponents are zero. Two ledgers are equal when they agree at every prime, and they are added prime by prime. The value of a ledger a is the product of the powers p ^ a(p). Positive fractions are compared by value. v(p, x) is the exponent of the prime p in the numerator of x minus its exponent in the denominator.")),
                Law("value-is-group-isomorphism", "value_is_group_isomorphism", "Ledgers and positive rational numbers are isomorphic groups",
                    And(
                        C("group", ledgers), C("group", positiveRatios),
                        C("isomorphism", value, ledgers, positiveRatios)),
                    "Addition of ledgers corresponds to multiplication of fractions. The theorem names the inverse map, which records the exponents of a fraction.",
                    "This is Omega.Arithmetic.PrimeLedger.value_isomorphism with group_laws and positiveRatioGroup_laws."),
                Law("ledgers-have-finite-support", "ledgers_have_finite_support", "Ledgers are the functions with finite support",
                    And(
                        All(
                            Vars(e, s),
                            If(
                                All(p, If(And(C("prime", p), Ne(C("e", p), D(0))), C("mem", p, s))),
                                Some(a, Eq(C("exponents", a), e)))),
                        All(
                            a,
                            And(
                                Some(
                                    s,
                                    And(
                                        C("allPrime", s), C("distinct", s),
                                        All(p, If(And(C("prime", p), Ne(C("a", p), D(0))), C("mem", p, s))))),
                                All(
                                    s,
                                    If(
                                        And(
                                            C("allPrime", s), C("distinct", s),
                                            All(p, If(And(C("prime", p), Ne(C("a", p), D(0))), C("mem", p, s)))),
                                        Similar(C("value", a), C("product", p, s, Pow(p, C("a", p))))))))),
                    "e is a function from the natural numbers to the integers, and s is a finite list. The first part says that every integer function whose nonzero values at primes lie in a finite list comes from a ledger. The second part says that for every ledger some finite list of different primes contains every prime with nonzero exponent, and that the product over any such list is the value.",
                    "This is Omega.Arithmetic.PrimeLedger.exists_of_finite_support, Omega.Arithmetic.mem_primesBelow_iff and Omega.Arithmetic.PrimeLedger.value_equivalent_product."),
                Law("natural-iff-exponents-nonnegative", "natural_iff_exponents_nonnegative", "A positive fraction is a natural number exactly when no exponent is negative",
                    All(
                        x,
                        If(
                            Lt(D(0), x),
                            Same(Some(n, Similar(x, n)), All(p, If(C("prime", p), Le(D(0), C("v", p, x))))))),
                    "n is a natural number.",
                    "This is Omega.Arithmetic.isNatural_iff_exponents_nonneg."),
                Law("denominator-divides-iff-exponents-nonnegative", "denominator_divides_iff_exponents_nonnegative", "When a fraction rule applies to a number",
                    All(
                        Vars(N, a, b),
                        If(
                            And(Lt(D(0), N), Lt(D(0), a), Lt(D(0), b), Eq(C("gcd", a, b), D(1))),
                            And(
                                Same(C("divides", b, N), C("divides", b, Times(N, a))),
                                Same(
                                    C("divides", b, N),
                                    All(
                                        p,
                                        If(
                                            C("prime", p),
                                            Le(D(0), Plus(C("v", p, N), Minus(C("v", p, a), C("v", p, b)))))))))),
                    "The rule multiplies N by the fraction a / b in lowest terms and applies when the result is a natural number. The exponents are integers here, so their difference may be negative. Without lowest terms the first equivalence fails: for N = 1 and a = b = 2, b divides N * a but not N.",
                    "This is Omega.Arithmetic.reduced_fraction_guard."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Similar(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equivalent, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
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
