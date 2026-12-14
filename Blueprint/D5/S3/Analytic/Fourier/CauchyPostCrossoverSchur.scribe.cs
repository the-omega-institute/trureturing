using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyPostCrossoverSchurDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Fourier/CauchyPostCrossoverSchur";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed two-by-two Cauchy hook Schur coefficient and its exceptional geometry.",
        H("Finite Cauchy hook coefficient"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-hook-schur-factorization"),
                DeclarationHandle.Create(Module + ".hook_schur_factorization"),
                H("Factorization of the hook determinant and Schur coefficient"),
                StatementSource.FromAuthor(Disp(Factorization())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The inputs are the four closed forms for the functional on the hooks "
                        + "(1), (2), (1,1), and (2,1). The first value is the pivot C. "
                        + "The second and third enter with minus signs, and the fourth "
                        + "enters with a plus sign. The scalar Schur complement is the "
                        + "last entry minus the product of the two off-diagonal entries "
                        + "divided by C. The coefficient multiplies this difference by "
                        + "the negative of the leading-coefficient ratio.")),
                    Paragraph(Text(
                        "Let H be the sum of the squares of the center and half-width, "
                        + "V the centered variance, Q the second-moment trace, and J the "
                        + "difference Q minus k times V. The determinant expansion cancels "
                        + "the C-squared terms. The identity Q² − V² = kJ reduces the "
                        + "remaining terms to a polynomial in the squared ratio of "
                        + "half-width to center. The factorization holds for each "
                        + "integer rank at least two and every positive half-width below "
                        + "the center. This is the finite calculation in equation (17). "
                        + "https://github.com/the-omega-institute/trureturing-books/issues/10420#issuecomment-7690670892"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-hook-exceptional-geometry"),
                DeclarationHandle.Create(Module + ".exceptional_geometry"),
                H("A unique exceptional squared cut ratio"),
                StatementSource.FromAuthor(Disp(ExceptionalGeometry())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The bracket polynomial is strictly increasing on the closed unit "
                        + "interval. Its endpoint values are −4 and 2V, and V is positive. "
                        + "Continuity therefore gives one zero in the open unit interval, "
                        + "with the sign determined by the side of the zero.")),
                    Paragraph(Text(
                        "The center and half-width are those of the reciprocal interval "
                        + "with endpoints 1/(d+m) and 1/d for positive d and m. Their "
                        + "squared ratio is the square of m/(2d+m). The determinant's "
                        + "prefactor and the pivot are positive. A positive "
                        + "leading-coefficient ratio then makes the signed coefficient "
                        + "positive below the exceptional squared ratio and negative "
                        + "above it. "
                        + "https://github.com/the-omega-institute/trureturing-requests/issues/2076"))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Par(Formula formula) => Seq(Open, formula, Close);

    private static Formula All(string name, Formula domain, Formula body) =>
        Seq(Forall, Sp, Par(Seq(F.Id(name), Colon, Sp, domain)), Comma, Sp, body);

    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.And, b);

    private static Formula Equivalent(Formula a, Formula b) =>
        Par(new Formula.Logic(a, FormulaLogicOperator.Iff, b));

    private static Formula Positive(Formula a) => Seq(D(0), Sp, Lt, Sp, a);

    private static Formula Square(Formula a) => new Formula.Power(a, D(2));

    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Factorization()
    {
        var k = F.Id("k");
        var c = F.Id("c");
        var h = F.Id("h");
        var r = F.Id("r");
        var pivot = Call("pivot", k, c, h);
        var det = Call("factoredDet", k, c, new Formula.Fraction(Square(h), Square(c)));
        var coefficient = Call("coefficient", k, c, h, r);
        var identities = And(Equal(Call("det", Call("hookMatrix", k, c, h)), det),
            Equal(coefficient, new Formula.Fraction(Multiply(Seq(Minus, r), det), pivot)));
        var conclusions = And(Positive(Call("variance", k)),
            And(Positive(Call("momentGap", k)), And(Positive(pivot), identities)));
        var interval = Seq(Positive(h), Sp, Implies, Sp, h, Sp, Lt, Sp, c,
            Sp, Implies, Sp, conclusions);
        return All("k", Naturals, Seq(D(2), Sp, Le, Sp, k, Sp, Implies, Sp,
            All("c", Reals, All("h", Reals, All("r", Reals, interval)))));
    }

    private static Formula ExceptionalGeometry()
    {
        var k = F.Id("k");
        var z = F.Id("z");
        var x = F.Id("x");
        var d = F.Id("d");
        var m = F.Id("m");
        var r = F.Id("r");
        var bracket = Call("bracket", k, x);
        var polynomial = All("x", Reals, Seq(D(0), Sp, Le, Sp, x, Sp, Le, Sp, D(1),
            Sp, Implies, Sp, And(Equivalent(Equal(bracket, D(0)), Equal(x, z)),
                And(Equivalent(Seq(bracket, Sp, Lt, Sp, D(0)), Seq(x, Sp, Lt, Sp, z)),
                    Equivalent(Positive(bracket), Seq(z, Sp, Lt, Sp, x))))));
        var c = Call("center", d, m);
        var h = Call("halfWidth", d, m);
        var cut = Square(Par(new Formula.Fraction(m, Seq(Multiply(D(2), d), Plus, m))));
        var coefficient = Call("coefficient", k, c, h, r);
        var physical = All("d", Reals, All("m", Reals, All("r", Reals,
            Seq(Positive(d), Sp, Implies, Sp, Positive(m), Sp, Implies, Sp, Positive(r),
                Sp, Implies, Sp,
                And(Equal(new Formula.Fraction(Square(h), Square(c)), cut),
                    And(Equivalent(Equal(coefficient, D(0)), Equal(cut, z)),
                        And(Equivalent(Positive(coefficient), Seq(cut, Sp, Lt, Sp, z)),
                            Equivalent(Seq(coefficient, Sp, Lt, Sp, D(0)),
                                Seq(z, Sp, Lt, Sp, cut)))))))));
        var exists = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("z"),
            Reals, And(Seq(D(0), Sp, Lt, Sp, z, Sp, Lt, Sp, D(1)),
                And(Par(polynomial), Par(physical))));
        return All("k", Naturals, Seq(D(2), Sp, Le, Sp, k, Sp, Implies, Sp, exists));
    }
}
