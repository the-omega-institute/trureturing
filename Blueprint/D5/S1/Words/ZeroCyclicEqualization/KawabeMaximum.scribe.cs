using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.ZeroCyclicEqualization;

internal sealed class KawabeMaximumDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/ZeroCyclicEqualization/KawabeMaximum.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/WordFactorizations/kawabe2026zerocyclicequalization");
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
                    + "M₀(n), or finding an exact formula, remains open.” Let p count zeros and w count ones. "
                    + "The cost is zero for identical words, for p ≤ 1, or for w ≤ 1. For distinct words "
                    + "with p and w at least two, the height at a position is the first word's prefix count "
                    + "of ones minus the second's, including the current position. A common one is a position "
                    + "where both words have a one. If no minimum-height position has a common one, or no "
                    + "maximum-height position has a common one, gap overlap gives the upper bound "
                    + "(p − 1)(w − 1). If at least one minimum-height position and at least one maximum-height "
                    + "position each have a common one, residual-potential slack gives the upper bound "
                    + "p(w − 2). Both products have factors summing to n − 2. For n at least "
                    + "four, set p to the floor of n/2 and w to n − p. The words 0^(p−1)101^(w−1) "
                    + "and 0^p1^w reach the bound. Their common vector inserts p − 1 zeros at "
                    + "original positions p through p + w − 2, inclusive, and zero elsewhere. "
                    + "Reading the second expansion from offset L − p, where L is the expanded "
                    + "length, gives the first. Every feasible vector for this pair costs at least "
                    + "(p − 1)(w − 1). The maximum "
                    + "is zero at lengths one, two and three. Subtraction and squaring on the "
                    + "right are over the integers before division, including at length one."))),
                DescribeRole.Theorem, new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kawabe-2026-zero-cyclic-equalization"), ResolutionKind.Proved)))));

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
