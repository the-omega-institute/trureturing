using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.EuclideanDivision;

internal sealed class ResidueWindowsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/EuclideanDivision/ResidueWindows";

    public DocumentDefinition Create()
    {
        Formula s = F.Id("s"), n = F.Id("N"), m = F.Id("m"), p = F.Id("p"), k = F.Id("k"), x = F.Id("x"), y = F.Id("y");
        Formula zero = D(0), prod = C("prod", s), lcm = C("lcm", s), power = Pow(p, C("k", p));
        return DocumentDefinition.Create(ScribeNode.Create(
            "How many numbers from zero on the remainders for a finite list of moduli tell apart: up to the least common multiple, and up to the product exactly for pairwise coprime moduli.",
            H("The numbers that finitely many remainders tell apart"),
            Blocks(
                Paragraph(Text("The moduli are the entries of a finite list s of natural numbers, and mem(m, s) says that m occurs in s. The product prod(s) and the least common multiple lcm(s) of the empty list are 1. All other letters stand for natural numbers, except k, which stands for a function on them.")),
                Paragraph(Text("The statement separates(s, N) says that two numbers below N with the same remainder for every modulus in s are equal. Division by zero leaves the whole number as remainder.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("window-lcm", "separates_iff_lcm", "The window of any moduli",
                    All(Vars(s, n), Same(C("separates", s, n), Or(Eq(lcm, zero), Le(n, lcm)))),
                    "The least common multiple is zero exactly when zero is a modulus. The remainder for the modulus zero is the number itself, so then all numbers are told apart.",
                    "This is Omega.Arithmetic.NatList.separates_iff_lcm."),
                Law("window-product", "coprime_iff_window_is_product", "The window ends at the product exactly for pairwise coprime moduli",
                    All(s, If(All(m, If(C("mem", m, s), Lt(zero, m))),
                        Same(C("pairwiseCoprime", s), All(n, Same(C("separates", s, n), Le(n, prod)))))),
                    "From left to right this is the bound for pairwise coprime moduli. From right to left the case N = prod(s) suffices. For the moduli 2 and 4 the numbers 0 and 4 have the same remainders, although both are below the product 8.",
                    "The clauses are Omega.Arithmetic.NatList.separates_iff_le_prod and separates_prod_iff."),
                Law("window-prime-powers", "prime_power_window_iff", "Remainders modulo powers of different primes",
                    All(Vars(n, s, k), If(And(All(p, If(C("mem", p, s), C("prime", p))), C("distinct", s)),
                        Same(All(Vars(x, y), If(And(Lt(x, n), Lt(y, n), All(p, If(C("mem", p, s), Eq(C("rem", x, power), C("rem", y, power))))), Eq(x, y))),
                            Le(n, C("prodOver", s, C("powers", k)))))),
                    "Here rem(x, m) is the remainder of x divided by m, distinct(s) says that no entry of s is repeated, and prodOver(s, powers(k)) is the product of p ^ k(p) over the entries p of s. An exponent may be zero, and then its prime contributes the factor 1.",
                    "With all exponents equal to 1 the primes in s tell the numbers below N apart exactly when N is at most their product.",
                    "This is Omega.Arithmetic.NatList.bounded_integer_crt_complete_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula Lt(Formula left, Formula right) => Rel(left, FormulaRelationOperator.LessThan, right);
    private static Formula Le(Formula left, Formula right) => Rel(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
