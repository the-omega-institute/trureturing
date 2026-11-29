using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Hyperbolic;

internal sealed class SunChenGudermannianRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Hyperbolic/SunChenGudermannianRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/sunchen2025gudermannian");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The published Gudermannian upper bound fails at eight and beyond.",
        H("Sun–Chen Gudermannian Conjecture 5"), Blocks(
            Describe.Lean(DescribeId.Create("sun-chen-gudermannian-integral"),
                DeclarationHandle.Create(Prefix + "gd"), H("Gudermannian"),
                StatementSource.FromAuthor(Disp(ForEveryReal(GudermannianFormula()))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The integrand is the reciprocal of the real hyperbolic cosine. "
                    + "The source gives the same function as arctan(sinh x). The proof verifies this equality "
                    + "from its derivative and value at zero."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sun-chen-gudermannian-approximation"),
                DeclarationHandle.Create(Prefix + "approximation"), H("Rational-power expression"),
                StatementSource.FromAuthor(Disp(ForEveryReal(ApproximationFormula()))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The exponent is the real number 59/94. The paper introduces this "
                    + "expression as a near-origin approximation in equation (17)."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sun-chen-gudermannian-claim"),
                DeclarationHandle.Create(Prefix + "claim"), H("The published conjecture"),
                StatementSource.FromAuthor(Disp(new Formula.Logic(
                    F.Id("claim"), FormulaLogicOperator.Iff, Parenthesized(ClaimFormula())))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Conjecture 5, printed p. 136, states the strict upper bound for every "
                    + "positive real input."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sun-chen-gudermannian-refuted"),
                DeclarationHandle.Create(Prefix + "result"), H("Refutation at eight"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("At eight, the proposed upper bound is strictly below 3/2 and the "
                        + "Gudermannian is strictly above 38/25. A rational integer-power comparison bounds the "
                        + "denominator, and bounds on the exponential and arctangent give the lower estimate.")),
                    Paragraph(Text("The proof establishes the strict reverse throughout the real interval "
                        + "[8, ∞). The proposed upper bound decreases there, and the Gudermannian increases. "
                        + "The refutation uses this estimate at eight."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("sun-chen-2025-gudermannian-conjecture-5"), ResolutionKind.Refuted)))));

    private static Formula At(string name, Formula input) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [input]);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula ForEveryReal(Formula body) =>
        Seq(Forall, Sp, F.Id("x"), Colon, Sp, Mathbb, Grp(F.Id("R")), Comma, Sp, body);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);

    private static Formula GudermannianFormula()
    {
        var x = F.Id("x");
        var t = F.Id("t");
        var integrand = new Formula.Fraction(D(1), At("cosh", t));
        return Equal(At("gd", x),
            Seq(Int, Underscore, Grp(D(0)), Caret, Grp(x), Sp, integrand, Thin, F.Id("d"), t));
    }

    private static Formula ApproximationFormula()
    {
        var x = F.Id("x");
        var numerator = Seq(new Formula.Fraction(D(5, 9), D(3, 5)), Thin, x);
        var squareTerm = Seq(new Formula.Fraction(D(4, 7), D(1, 0, 5)), Thin,
            new Formula.Power(x, D(2)));
        var power = new Formula.Power(Parenthesized(Seq(D(1), Plus, squareTerm)),
            new Formula.Fraction(D(5, 9), D(9, 4)));
        var denominator = Seq(new Formula.Fraction(D(2, 4), D(3, 5)), Plus, power);
        return Equal(At("approximation", x), new Formula.Fraction(numerator, denominator));
    }

    private static Formula ClaimFormula()
    {
        var x = F.Id("x");
        return ForEveryReal(new Formula.Logic(Less(D(0), x), FormulaLogicOperator.Implies,
            Less(At("gd", x), At("approximation", x))));
    }
}
