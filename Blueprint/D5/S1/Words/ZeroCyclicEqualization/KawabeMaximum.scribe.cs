using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.ZeroCyclicEqualization;

internal sealed class KawabeMaximumDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/ZeroCyclicEqualization/KawabeMaximum.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Words/kawabe2026zerocyclicequalization");
    private static readonly Formula N = F.Id("n");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An exact maximum for the cost of simultaneous zero insertion.",
        H("The Worst-Case Cost of Zero-Cyclic Equalization"),
        Blocks(
            Describe.Lean(DescribeId.Create("kawabe-zero-cyclic-maximum"),
                DeclarationHandle.Create(Prefix + "worstCaseCost"), H("Worst-case minimum cost"),
                StatementSource.FromAuthor(MaximumFormula()), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The word positions are Fin n and the letters are Boolean. At each original "
                    + "position t the same natural number of zeros is appended to the original bit "
                    + "in each word. The sum of these numbers is the insertion cost. A vector "
                    + "equalizes the words when one expanded word is a cyclic rotation of the other. "
                    + "The minimum ranges over all common vectors that equalize the words. "
                    + "The maximum ranges over all pairs of length n with the same number of ones."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("kawabe-zero-cyclic-exact-value"),
                DeclarationHandle.Create(Prefix + "worstCase_zeroCyclicCost"), H("Exact value at every positive length"),
                StatementSource.FromAuthor(ResultFormula()), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Kawabe asks in section 8, page 16, “Determining the lower-order terms in "
                    + "M₀(n), or finding an exact formula, remains open.” If either extremal "
                    + "prefix height is free of common ones, gap overlap yields the upper product "
                    + "(p − 1)(w − 1), where p counts zeros and w counts ones. If both extrema "
                    + "have common ones, residual-potential slack yields p(w − 2). Both products "
                    + "have factors summing to n − 2 in the nondegenerate cases. For n at least "
                    + "four, the balanced words of Lemma 6.1 reach the upper bound. The maximum "
                    + "is zero at lengths one, two and three. Subtraction and squaring on the "
                    + "right are over the integers before division, including at length one."))),
                DescribeRole.Theorem))));

    private static Formula Maximum() => new Formula.Apply(
        new Formula.Subscript(F.Id("M"), D(0)), [N]);

    private static Formula Weight(Formula word) => new Formula.Apply(F.Id("weight"), [word]);

    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula OverLength(Formula body) => Disp(new Formula.BindMany(
        FormulaQuantifier.ForAll, [new(FormulaIdentifier.Create("n"), Naturals())], body));

    private static Formula MaximumFormula()
    {
        var u = F.Id("u");
        var v = F.Id("v");
        var words = new Formula.Power(Seq(OpenBrace, D(0), Comma, D(1), CloseBrace), N);
        var condition = Seq(u, Comma, v, Sp, InMacro, Sp, words, Comma, Sp,
            new Formula.Relation(Weight(u), FormulaRelationOperator.Equal, Weight(v)));
        return OverLength(new Formula.Relation(Maximum(), FormulaRelationOperator.Equal,
            Seq(new Formula.Subscript(Max, condition), Sp,
                new Formula.Apply(F.Id("zeroCyclicCost"), [u, v]))));
    }

    private static Formula ResultFormula()
    {
        var signedDifference = Seq(Open, N, Sp, Minus, Sp, D(2), Close);
        var value = new Formula.Floor(
            new Formula.Fraction(new Formula.Power(signedDifference, D(2)), D(4)));
        return OverLength(Seq(D(0), Sp, Lt, Sp, N, Sp, Implies, Sp,
            new Formula.Relation(Maximum(), FormulaRelationOperator.Equal, value)));
    }
}
