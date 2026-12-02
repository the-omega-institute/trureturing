using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.AnalyticClosure;

internal sealed class OeisA023433ExactConstantDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/AnalyticClosure/OeisA023433ExactConstant.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/phuc2026a023433");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact leading constant of the generalized Catalan sequence OEIS A023433.",
        H("The OEIS A023433 leading constant"),
        Blocks(
            Describe.Lean(DescribeId.Create("a023433-linear-factor"), DeclarationHandle.Create(Prefix + "linearFactor"),
                H("linearFactor"), StatementSource.FromAuthor(Disp(LinearFactorFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The linear term in the quadratic has coefficient minus this polynomial."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("a023433-growth-polynomial"), DeclarationHandle.Create(Prefix + "growthPolynomial"),
                H("growthPolynomial"), StatementSource.FromAuthor(Disp(GrowthFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The growth equation uses the reciprocal of the smallest positive discriminant zero."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("a023433-quoted-constant"), DeclarationHandle.Create(Prefix + "quotedConstant"),
                H("quotedConstant"), StatementSource.FromAuthor(Disp(ConstantFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The square root is real and nonnegative."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("a023433-generating-function"), DeclarationHandle.Create(Prefix + "generatingFunction"),
                H("generatingFunction"), StatementSource.FromAuthor(Disp(GeneratingFunctionFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The inverse is a formal power series because the linear factor has constant coefficient one. "
                    + "The Catalan series in the formula has real coefficients."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("a023433-coefficient"), DeclarationHandle.Create(Prefix + "a"),
                H("a"), StatementSource.FromAuthor(Disp(All("n", Naturals(),
                    Equal(Call("a", F.Id("n")), Coefficient(F.Id("n"), F.Id("generatingFunction")))))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The coefficient index starts at zero as in the OEIS offset."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("a023433-exact-limit"), DeclarationHandle.Create(Prefix + "result"),
                H("result"), StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The quadratic equation has a unique real formal power series solution. There is a unique "
                        + "growth root above 2, and the normalized coefficients tend to the quoted positive constant at that root.")),
                    Paragraph(Text("The discriminant has one simple zero in its first closed disk of vanishing. Removing its "
                        + "linear factor leaves a zero-free function on a larger disk. The square root of that function has "
                        + "exponentially bounded coefficients. Stirling's limit for the Catalan coefficients and dominated "
                        + "convergence transfer the square-root asymptotic through convolution. The coefficient shift "
                        + "by three and the growth polynomial determine the amplitude."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("oeis-a023433-exact-constant"), ResolutionKind.Proved)))));

    private static Formula LinearFactorFormula()
    {
        Formula z = F.Id("z");
        return Seq(Forall, Sp, F.Id("R"), Colon, Sp, F.Id("Type"), Comma, Sp,
            OpenBracket, Call("Ring", F.Id("R")), CloseBracket, Comma, Sp,
            All("z", F.Id("R"), Equal(Call("linearFactor", z),
                Add(Add(Subtract(D(1), z), Power(z, 3)), Power(z, 4)))));
    }

    private static Formula GrowthFormula()
    {
        Formula d = F.Id("d");
        return All("d", Reals(), Equal(Call("growthPolynomial", d),
            Subtract(Subtract(Subtract(Add(Subtract(Power(d, 5), Multiply(D(2), Power(d, 4))),
                Power(d, 3)), Power(d, 2)), Multiply(D(2), d)), D(1))));
    }

    private static Formula ConstantFormula()
    {
        Formula d = F.Id("d");
        Formula q = Add(Add(Subtract(Power(d, 4), Multiply(D(2), Power(d, 3))),
            Multiply(D(5), Power(d, 2))), d);
        return All("d", Reals(), Equal(Call("quotedConstant", d),
            new Formula.Fraction(Seq(Sqrt, Grp(new Formula.Fraction(q, Pi))), D(2))));
    }

    private static Formula GeneratingFunctionFormula()
    {
        Formula x = F.Id("X");
        Formula b = Call("linearFactor", x);
        Formula inverse = new Formula.Fraction(D(1), b);
        Formula argument = new Formula.Fraction(Power(x, 3), Power(b, 2));
        return Equal(F.Id("generatingFunction"), Multiply(inverse, Call("catalanSeries", argument)));
    }

    private static Formula Equation(Formula a) => Equal(
        Add(Subtract(Multiply(Power(F.Id("X"), 3), Power(a, 2)),
            Multiply(Call("linearFactor", F.Id("X")), a)), D(1)), D(0));

    private static Formula ResultFormula()
    {
        Formula a = F.Id("A");
        Formula f = F.Id("generatingFunction");
        Formula d = F.Id("d");
        Formula n = F.Id("n");
        Formula aboveTwo = Seq(D(2), Lt, d);
        Formula root = Equal(Call("growthPolynomial", d), D(0));
        Formula constant = Call("quotedConstant", d);
        Formula index = Seq(n, InMacro, Naturals(), Comma, Sp, n, To, Infty);
        Formula normalized = new Formula.Fraction(
            Multiply(new Formula.Power(Parenthesized(Seq(n, Colon, Sp, Reals())),
                new Formula.Fraction(D(3), D(2))), Call("a", n)),
            new Formula.Power(d, n));
        Formula limit = Equal(Seq(Lim, Underscore, Grp(index), normalized), constant);
        Formula uniqueRoot = Seq(Exists, Bang, Sp, d, Colon, Sp, Reals(), Comma, Sp,
            aboveTwo, Sp, Land, Sp, root);
        Formula atEachRoot = All("d", Reals(), Seq(aboveTwo, Sp, Implies, Sp, root, Sp, Implies, Sp,
            Parenthesized(Seq(D(0), Lt, constant, Sp, Land, Sp, limit))));
        return Seq(Parenthesized(Equation(f)), Sp, Land, Sp,
            Parenthesized(All("A", Call("PowerSeries", Reals()),
                Seq(Equation(a), Sp, Implies, Sp, Equal(a, f)))),
            Sp, Land, Sp, Parenthesized(uniqueRoot), Sp, Land, Sp, Parenthesized(atEachRoot));
    }

    private static Formula Coefficient(Formula n, Formula a) =>
        Seq(OpenBracket, new Formula.Power(F.Id("X"), n), CloseBracket, a);
    private static Formula Power(Formula value, byte exponent) => new Formula.Power(value, D(exponent));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Reals() => Seq(Mathbb, Grp(F.Id("R")));
}
