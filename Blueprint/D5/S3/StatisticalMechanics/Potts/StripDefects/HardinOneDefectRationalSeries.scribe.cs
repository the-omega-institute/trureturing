using F = StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.Potts.StripDefects;

internal sealed class HardinOneDefectRationalSeriesDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/StatisticalMechanics/Potts/StripDefects/HardinOneDefectRationalSeries";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Five exact formal generating functions for one-defect three-colour strips.",
        H("One-defect strip generating functions"),
        Blocks(
            Paragraph(Text("The count a(m) uses colours 0, 1 and 2 in order of first appearance "
                + "in row-major order. Exactly one horizontal, diagonal or antidiagonal bond "
                + "has equal colours. Column width fixes the second dimension of the array "
                + "and row height fixes the first. The series lies in the integer formal power "
                + "series ring and coefficient j is the count at size j+1. This removes one "
                + "power of the variable from the OEIS convention. The Formula sections credit "
                + "Barker for A229529, A229530, A229535 and A229536 and Mathar for A229531.")),
            Paragraph(Text("The transfer counts labelled colourings. For each strip size a "
                + "constant colouring has either zero or at least two equal-colour bonds, so "
                + "every one-defect colouring uses at least two colours. Its six relabelings "
                + "have one row-major canonical representative. The accepted forward weights "
                + "divided by six supply the finite prefix in each case.")),
            Paragraph(Text("The coefficient of the product with the squared denominator is "
                + "the truncated convolution of denominator coefficients with the strip counts. "
                + "The prefix gives the displayed numerator coefficients and the recurrence "
                + "makes every later coefficient zero. Each denominator has constant term one, "
                + "so its square has an inverse in the integer formal power series ring.")),
            Describe.Lean(DescribeId.Create("poly"), DeclarationHandle.Create(Module + ".poly"),
                H("Ascending polynomial coefficients"),
                StatementSource.FromAuthor(Disp(PolynomialRules())),
                AssessedProvenance.FromRepo(Source("529")),
                Blocks(Paragraph(Text("For an empty list the polynomial is zero. Prepending b "
                    + "replaces the polynomial p by b + zp. Thus each displayed list starts "
                    + "with the constant term."))), DescribeRole.Definition),
            Series("529", "Column width three",
                [2, -12, 36, -32, 8], [1, -5, 2],
                "The transfer gives 2, 8, 58, 356, 2038. The recurrence starts at size 6."),
            Series("530", "Column width four",
                [6, -48, 199, -274, 105], [1, -7, 4],
                "The transfer gives 6, 36, 361, 3064, 24344. The recurrence starts at size 6."),
            Series("531", "Column width five",
                [16, -336, 3028, -13796, 29024, -13632, -37242, 42716, 1056, -16592, 7230, -1160, 64], [1, -14, 45, -15, -36, 19, -2],
                "The transfer gives 16, 112, 1588, 19276, 221096, 2451728, 26566266, 283010776, "
                    + "2975590424, 30959068528, 319352065652, 3270635802440, 33292532186562. The recurrence starts at size 14."
                    + " Mathar writes the unshifted series as 16z plus 2z squared times P divided by the square of −q."
                    + " The coefficients of P in ascending order are 56, -774, 3422, -4472, -4384, "
                    + "9787, -1410, -3840, 2168, -425, 28."
                    + " Shifting by one power and taking a common denominator gives the numerator 16q squared plus 2zP."),
            Series("535", "Row height two",
                [0, 4, -8, 4], [1, -2, -2],
                "The transfer gives 0, 4, 8, 36. The recurrence starts at size 5."),
            Series("536", "Row height three",
                [0, 20, -62, 33, 40, -3, -16, 4], [1, -3, -4, 2],
                "The transfer gives 0, 20, 58, 361, 1588, 7460, 33136, 146300. The recurrence starts at size 9."))));

    private static LibraryNoteRef Source(string id) => LibraryNoteRef.Create("D5/L/SpinModels/hardin2013a229" + id);

    private static DocumentBlock Series(string id, string title, int[] numerator, int[] denominator, string proof)
    {
        var j = V("j");
        var a = Call("HardinA229" + id + "Strip.a", Seq(j, Sp, Plus, Sp, D(1)));
        var lhs = Call("PowerSeries.mk", Seq(LambdaLower, Sp, j, Sp, Mapsto, Sp,
            Open, a, Colon, Sp, Integers(), Close));
        var qSquared = new Formula.Power(Call("poly", Coefficients(denominator)), D(2));
        var rhs = new Formula.Fraction(Call("poly", Coefficients(numerator)), qSquared);
        return Describe.Lean(DescribeId.Create("a229" + id + "-series"),
            DeclarationHandle.Create(Module + ".a229" + id + "_series"), H(title),
            StatementSource.FromAuthor(Disp(Eq(lhs, rhs))),
            AssessedProvenance.FromRepo(Source(id)),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);
    }

    private static Formula PolynomialRules()
    {
        var b = V("b");
        var coefficients = V("bs");
        var constant = Eq(Call("poly", Coefficients([])), D(0));
        var step = Eq(Call("poly", Call("List.cons", b, coefficients)),
            Seq(b, Sp, Plus, Sp, V("z"), Call("poly", coefficients)));
        return Seq(constant, Comma, Sp, step);
    }

    private static Formula Coefficients(int[] coefficients)
    {
        var pieces = new List<Formula> { OpenBracket };
        foreach (var coefficient in coefficients)
        {
            if (pieces.Count > 1)
                pieces.AddRange([Comma, Sp]);
            if (coefficient < 0)
                pieces.Add(Minus);
            int magnitude = coefficient < 0 ? -coefficient : coefficient;
            pieces.Add(D(magnitude.ToString(System.Globalization.CultureInfo.InvariantCulture)
                .Select(digit => (byte)(digit - '0')).ToArray()));
        }
        pieces.Add(CloseBracket);
        return Seq(pieces.ToArray());
    }

    private static Formula Integers() => Seq(Mathbb, Grp(V("Z")));
    private static Formula V(string name) => new Formula.Symbol(FormulaIdentifier.Create(name));
    private static Formula Call(string name, params Formula[] operands) =>
        new Formula.Apply(Seq(Operatorname, Grp(Seq(name.Split('.')
            .SelectMany((part, index) => index == 0 ? new[] { V(part) } : [Dot, V(part)])
            .ToArray()))), [.. operands]);
    private static Formula Eq(Formula left, Formula right) => Seq(left, Sp, F.Eq, Sp, right);
}
