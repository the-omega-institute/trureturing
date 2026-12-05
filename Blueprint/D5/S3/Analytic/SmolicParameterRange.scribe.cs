using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic;

internal sealed class SmolicParameterRangeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/SmolicParameterRange.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/HilbertOperators/smolic2026spectralmeasures");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Smolić's auxiliary function is nonnegative on the real half-line throughout an explicit parameter rectangle, with zeros exactly at zero and pi.",
        H("A parameter rectangle for Smolić's auxiliary inequality"),
        Blocks(
            Describe.Lean(DescribeId.Create("smolic-eta"), DeclarationHandle.Create(Prefix + "eta"),
                H("The auxiliary function"), StatementSource.FromAuthor(Disp(Definition())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Section 7 of arXiv:2611.05462v1 gives this formula. For real exponents the theorem uses its common nonnegative real half-line. The term with exponent q is multiplied by sin(x), so its value at zero is zero also when q = 0."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("smolic-parameter-rectangle"),
                DeclarationHandle.Create(Prefix + "nonneg_and_zero_iff"),
                H("Nonnegativity and the exact zero set"),
                StatementSource.FromAuthor(Disp(Theorem())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Theorem A.4 proves the q = 0 specialization for p > 0 on the half-line. Theorem A.3 treats (p,q) = (2,1) on the whole real line. The displayed rectangle includes its four edges and gives the open rectangle (3/4,3/2) × (0,1/4) of area 3/16. Its subrectangle with q ∈ (1/16,1/4) has both lower endpoints strictly positive.")),
                    Paragraph(Text("Write y = x/π and N = 1 − cos(x). On 0 < x < 2π, divide y^p + (p/π)y^q sin(x) by N. The sign of its derivative is the sign of p[1 − y^(1+q−p)(1 − q sin(x)/x)] − x sin(x)/N. Half-angle bounds put x sin(x)/N above 2(1−y) to the left of π and below it to the right. The complementary power estimate uses 1+q−p ≤ 1, the nonnegative factor 1−q sin(x)/x, and |sin(x)| ≤ |x−π| on the first period. Since p(1+q) ≤ 15/8 < 2, the quotient decreases to 1/2 at π and increases afterwards.")),
                    Paragraph(Text("For 2π ≤ x < 3π, sine is nonnegative and y^p > 1. For x ≥ 3π, factor y^q out of the two powered terms. Here y^q ≥ 1, y^(p−q) ≥ √y ≥ √3 > 3/2, and p/π < 1/2. These bounds give strict positivity throughout the tail. Evaluating the original formula at 0 and π proves both zeros. The maximal parameter range remains open."))),
                DescribeRole.Theorem))));

    private static Formula X(string name) => F.Id(name);
    private static Formula Pi => F.Pi;
    private static Formula Real => Seq(Mathbb, Grp(X("R")));
    private static Formula Call(string function, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(function), [.. args]);
    private static Formula Ratio(Formula a, Formula b) => new Formula.Fraction(a, b);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Parens(Formula a) => Seq(Open, a, Close);
    private static Formula Eta => Call("eta", X("p"), X("q"), X("x"));
    private static Formula Definition()
    {
        var y = Parens(Ratio(X("x"), Pi));
        return Eq(Eta, Seq(Call("cos", X("x")), Minus, D(1), Plus,
            D(2), new Formula.Power(y, X("p")), Plus,
            Ratio(Seq(D(2), X("p")), Pi), new Formula.Power(y, X("q")), Call("sin", X("x"))));
    }

    private static Formula Theorem() => Seq(
        Forall, Sp, X("p"), Comma, X("q"), Comma, X("x"), Colon, Real, Comma, Sp,
        Le(Ratio(D(3), D(4)), X("p")), Sp, Land, Sp, Le(X("p"), Ratio(D(3), D(2))), Sp, Land, Sp,
        Le(D(0), X("q")), Sp, Land, Sp, Le(X("q"), Ratio(D(1), D(4))), Sp, Land, Sp,
        Le(D(0), X("x")), Sp, Implies, Sp,
        Le(D(0), Eta), Sp, Land, Sp, Parens(Seq(Eq(Eta, D(0)), Sp, Iff, Sp,
            Parens(Seq(Eq(X("x"), D(0)), Sp, Lor, Sp, Eq(X("x"), Pi))))));
}
