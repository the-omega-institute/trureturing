using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.AnalyticClosure;

internal sealed class OeisA082489ExactConstantDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/AnalyticClosure/OeisA082489ExactConstant.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/phuc2026a082489");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact positive leading constant of the five-factor binomial sum OEIS A082489.",
        H("The OEIS A082489 leading constant"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("a082489-sequence"),
                DeclarationHandle.Create(Prefix + "a"),
                H("a"),
                StatementSource.FromAuthor(Disp(SequenceFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The sum includes both endpoints for every natural n, including n = 0. "
                    + "The five upper arguments are n, n+k, n+2k, n+3k, and n+4k."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("a082489-growth-polynomial"),
                DeclarationHandle.Create(Prefix + "growthPolynomial"),
                H("growthPolynomial"),
                StatementSource.FromAuthor(Disp(GrowthPolynomialFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The OEIS entry writes the growth equation in expanded form."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("a082489-constant-polynomial"),
                DeclarationHandle.Create(Prefix + "constantPolynomial"),
                H("constantPolynomial"),
                StatementSource.FromAuthor(Disp(ConstantPolynomialFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The coefficients come from Le Duy Phuc's exact-constant conjecture."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("a082489-quoted-constant"),
                DeclarationHandle.Create(Prefix + "quotedConstant"),
                H("quotedConstant"),
                StatementSource.FromAuthor(Disp(QuotedConstantFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The square root is the nonnegative real square root."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("a082489-exact-limit"),
                DeclarationHandle.Create(Prefix + "result"),
                H("result"),
                StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "There is exactly one real d > 1 with growthPolynomial(d) = 0. For every such d, "
                        + "quotedConstant(d) is strictly positive and the limit holds through the natural numbers.")),
                    Paragraph(Text(
                        "Set x = (d-1)/(d+4) and u_j = 1+jx. The binomial masses use "
                        + "sample sizes n+jk and probabilities x/u_j. The five probability "
                        + "weights telescope to d raised to -n. In the central window "
                        + "|k-nx| <= n^(7/12), each mass has a uniform relative Gaussian "
                        + "estimate and the variance and exponent corrections tend to zero. "
                        + "Outside that window the first mass bounds the product. The "
                        + "Gaussian lattice sum gives the leading constant, and the "
                        + "growth equation identifies its positive square root branch."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("oeis-a082489-exact-constant"), ResolutionKind.Proved)))));

    private static Formula SequenceFormula()
    {
        Formula n = F.Id("n");
        Formula k = F.Id("k");
        Formula j = F.Id("j");
        Formula summand = Seq(
            Sum, Underscore, Grp(k, Eq, D(0)), Caret, Grp(n),
            Prod, Underscore, Grp(j, Eq, D(0)), Caret, Grp(D(4)),
            new Formula.Apply(Qualified("Nat", "choose"), [Add(n, Multiply(j, k)), k]));
        return All("n", Naturals(), Equal(Call("a", n), summand));
    }

    private static Formula GrowthPolynomialFormula()
    {
        Formula d = F.Id("d");
        Formula polynomial = Subtract(
            new Formula.Power(Parenthesized(Subtract(d, D(1))), D(5)),
            Multiply(D(3, 1, 2, 5), new Formula.Power(d, D(4))));
        return All("d", Reals(), Equal(Call("growthPolynomial", d), polynomial));
    }

    private static Formula ConstantPolynomialFormula()
    {
        Formula d = F.Id("d");
        Formula quartic = Multiply(Seq(Minus, D(7, 2)), new Formula.Power(d, D(4)));
        Formula cubic = Multiply(D(2, 2, 5, 3, 4, 4), new Formula.Power(d, D(3)));
        Formula quadratic = Multiply(D(4, 9, 3, 6, 0), new Formula.Power(d, D(2)));
        Formula linear = Multiply(D(5, 6, 1), d);
        Formula polynomial = Subtract(Add(Add(Add(quartic, cubic), quadratic), linear), D(1, 9, 3));
        return All("d", Reals(), Equal(Call("constantPolynomial", d), polynomial));
    }

    private static Formula QuotedConstantFormula()
    {
        Formula d = F.Id("d");
        Formula radicand = new Formula.Fraction(Call("constantPolynomial", d), new Formula.Power(Pi, D(4)));
        Formula constant = new Formula.Fraction(Seq(Sqrt, Grp(radicand)), D(1, 0, 0));
        return All("d", Reals(), Equal(Call("quotedConstant", d), constant));
    }

    private static Formula ResultFormula()
    {
        Formula d = F.Id("d");
        Formula n = F.Id("n");
        Formula aboveOne = Seq(D(1), Lt, d);
        Formula root = Equal(Call("growthPolynomial", d), D(0));
        Formula constant = Call("quotedConstant", d);
        Formula index = Seq(n, InMacro, Naturals(), Comma, Sp, n, To, Infty);
        Formula normalized = new Formula.Fraction(
            Multiply(new Formula.Power(Cast(n, Reals()), D(2)), Cast(Call("a", n), Reals())),
            new Formula.Power(d, n));
        Formula limit = Equal(Seq(Lim, Underscore, Grp(index), normalized), constant);
        Formula uniqueRoot = Seq(Exists, Bang, Sp, d, Colon, Sp, Reals(), Comma, Sp,
            aboveOne, Sp, Land, Sp, root);
        Formula positiveLimit = Seq(D(0), Lt, constant, Sp, Land, Sp, limit);
        Formula atEachRoot = All("d", Reals(), Seq(aboveOne, Sp, Implies, Sp, root, Sp, Implies, Sp,
            Parenthesized(positiveLimit)));
        return Seq(Parenthesized(uniqueRoot), Sp, Land, Sp, Parenthesized(atEachRoot));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Qualified(string owner, string name) =>
        Seq(Operatorname, Grp(F.Id(owner), Dot, F.Id(name)));
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Cast(Formula value, Formula type) => Parenthesized(Seq(value, Colon, Sp, type));
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Reals() => Seq(Mathbb, Grp(F.Id("R")));
}
