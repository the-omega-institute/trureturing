using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.AnalyticClosure;

internal sealed class OeisA229049ExactConstantDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/AnalyticClosure/OeisA229049ExactConstant.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/phuc2026a229049");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact leading constant for the six-factor binomial sum OEIS A229049.",
        H("The OEIS A229049 leading constant"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("a229049-sequence"),
                DeclarationHandle.Create(Prefix + "a"),
                H("a"),
                StatementSource.FromAuthor(Disp(SequenceFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The six upper arguments run from n to n+5k. The sum begins at k = 0 "
                    + "and includes k = n for every natural n."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("a229049-growth-polynomial"),
                DeclarationHandle.Create(Prefix + "growthPolynomial"),
                H("growthPolynomial"),
                StatementSource.FromAuthor(Disp(GrowthPolynomialFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The growth equation in the OEIS entry is written in expanded form."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("a229049-constant-polynomial"),
                DeclarationHandle.Create(Prefix + "constantPolynomial"),
                H("constantPolynomial"),
                StatementSource.FromAuthor(Disp(ConstantPolynomialFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Le Duy Phuc specifies the positive root of this even polynomial."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("a229049-exact-limit"),
                DeclarationHandle.Create(Prefix + "result"),
                H("result"),
                StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The growth root d > 1 and the constant root r > 0 are each unique. "
                        + "The normalized sequence converges through all natural indices to r divided by pi to the power 5/2.")),
                    Paragraph(Text(
                        "At x = (d-1)/(d+5), the six binomial probability weights at sample sizes n+jk "
                        + "and parameters x/(1+jx) telescope to the reciprocal of d to the power n. "
                        + "In the window |k-nx| at most n to the power 7/12, the moving binomial Gaussian "
                        + "estimates give a uniform relative estimate. The first mass bounds the product "
                        + "outside this window. Summing the central Gaussian gives the leading constant.")),
                    Paragraph(Text(
                        "Writing u = 1/x, the square of the normalized root is u cubed times "
                        + "(u+5) squared divided by 192. Polynomial division by the reciprocal saddle "
                        + "equation verifies the exact root. The squared-root equation has no root "
                        + "at or above 1/3. On (0,1/3), the change of variable z = t/(3(1+t)) "
                        + "reduces uniqueness to a strictly increasing rational expression for t > 0."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("oeis-a229049-exact-constant"), ResolutionKind.Proved)))));

    private static Formula SequenceFormula()
    {
        Formula n = F.Id("n");
        Formula k = F.Id("k");
        Formula j = F.Id("j");
        Formula summand = Seq(
            Sum, Underscore, Grp(k, Eq, D(0)), Caret, Grp(n),
            Prod, Underscore, Grp(j, Eq, D(0)), Caret, Grp(D(5)),
            new Formula.Apply(Seq(Operatorname, Grp(F.Id("Nat"), Dot, F.Id("choose"))),
                [Add(n, Multiply(j, k)), k]));
        return All("n", Naturals(), Equal(Call("a", n), summand));
    }

    private static Formula GrowthPolynomialFormula()
    {
        Formula d = F.Id("d");
        Formula polynomial = Subtract(
            new Formula.Power(Parenthesized(Subtract(d, D(1))), D(6)),
            Multiply(D(4, 6, 6, 5, 6), new Formula.Power(d, D(5))));
        return All("d", Reals(), Equal(Call("growthPolynomial", d), polynomial));
    }

    private static Formula ConstantPolynomialFormula()
    {
        Formula r = F.Id("r");
        Formula degreeTwelve = Multiply(D(2, 3, 1, 9, 2, 8, 2, 3, 3, 9, 8, 4),
            new Formula.Power(r, D(1, 2)));
        Formula degreeTen = Multiply(D(4, 3, 4, 8, 6, 5, 4, 3, 8, 7, 2), new Formula.Power(r, D(1, 0)));
        Formula degreeEight = Multiply(D(4, 3, 6, 9, 4, 1, 6, 1, 9, 2, 0), new Formula.Power(r, D(8)));
        Formula degreeSix = Multiply(D(8, 4, 1, 4, 1, 6, 7, 0, 4, 0), new Formula.Power(r, D(6)));
        Formula degreeFour = Multiply(D(1, 1, 9, 9, 8, 0, 8, 0, 0, 0), new Formula.Power(r, D(4)));
        Formula degreeTwo = Multiply(D(5, 2, 1, 1, 6, 6, 7, 2, 0), new Formula.Power(r, D(2)));
        Formula polynomial = Subtract(
            Add(Add(Add(Subtract(Subtract(degreeTwelve, degreeTen), degreeEight),
                degreeSix), degreeFour), degreeTwo),
            D(1, 4, 1, 4, 2, 0, 7, 6, 1));
        return All("r", Reals(), Equal(Call("constantPolynomial", r), polynomial));
    }

    private static Formula ResultFormula()
    {
        Formula d = F.Id("d");
        Formula r = F.Id("r");
        Formula n = F.Id("n");
        Formula aboveOne = Seq(D(1), Lt, d);
        Formula growthZero = Equal(Call("growthPolynomial", d), D(0));
        Formula aboveZero = Seq(D(0), Lt, r);
        Formula constantZero = Equal(Call("constantPolynomial", r), D(0));
        Formula exponent = new Formula.Fraction(D(5), D(2));
        Formula index = Seq(n, InMacro, Naturals(), Comma, Sp, n, To, Infty);
        Formula normalized = new Formula.Fraction(
            Multiply(new Formula.Power(Cast(n, Reals()), exponent), Cast(Call("a", n), Reals())),
            new Formula.Power(d, n));
        Formula limit = Equal(Seq(Lim, Underscore, Grp(index), normalized),
            new Formula.Fraction(r, new Formula.Power(Pi, exponent)));
        Formula uniqueGrowth = Seq(Exists, Bang, Sp, d, Colon, Sp, Reals(), Comma, Sp,
            aboveOne, Sp, Land, Sp, growthZero);
        Formula uniqueConstant = Seq(Exists, Bang, Sp, r, Colon, Sp, Reals(), Comma, Sp,
            aboveZero, Sp, Land, Sp, constantZero);
        Formula atAllRoots = All("d", Reals(), All("r", Reals(),
            Seq(aboveOne, Sp, Implies, Sp, growthZero, Sp, Implies, Sp, aboveZero,
                Sp, Implies, Sp, constantZero, Sp, Implies, Sp, limit)));
        return Seq(Parenthesized(uniqueGrowth), Sp, Land, Sp, Parenthesized(uniqueConstant),
            Sp, Land, Sp, Parenthesized(atAllRoots));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Cast(Formula value, Formula type) => Parenthesized(Seq(value, Colon, Sp, type));
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Reals() => Seq(Mathbb, Grp(F.Id("R")));
}
