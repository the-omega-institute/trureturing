using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NecklaceRows;

internal sealed class AmdeberhanCanMollProblem36Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NecklaceRows/AmdeberhanCanMollProblem36.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/amdeberhancanmoll2011brokenbracelets");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exactly the necklace rows of indices one and three are infinitely log-concave among positive indices.",
        H("Infinite log-concavity of necklace coefficients"),
        Blocks(
            Definition("necklace", "The necklace polynomial",
                NecklaceFormula(),
                "Equation (3.2) on printed page 10 of arXiv:1106.4693v1 defines the polynomial over the rationals. "
                + "The exponent t/2 is the natural quotient and t % 2 is the remainder."),
            Definition("row", "The coefficient row",
                RowFormula(),
                "The coefficient at each integer index in the range zero through t comes from the polynomial. "
                + "All other entries are zero."),
            Definition("L", "The log-concavity operator",
                OperatorFormula(),
                "Problem 3.6 on printed pages 11 and 12 applies this formula to a nonnegative sequence. "
                + "The same formula on rational sequences defines the iterates, which preserve the zero extension."),
            Definition("InfinitelyLogConcave", "Infinite log-concavity",
                InfiniteFormula(),
                "Every entry is nonnegative at every iterate, including the original row at iteration zero."),
            Definition("claim", "The assertion in Problem 3.6",
                Seq(F.Id("claim"), Sp, F.Iff, Sp, Bracket(ClaimBody())),
                "For every positive t and every iterate, all coefficients at indices zero through t are nonnegative. "
                + "Preservation of the zero extension makes this equivalent to testing all integer indices."),
            Describe.Lean(DescribeId.Create("amdeberhan-can-moll-problem-36-result"),
                DeclarationHandle.Create(Prefix + "result"), H("Failure at the second iteration"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Bracket(ClaimBody())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For the row of index two, the initial entries (1, 1, 1) become (1, 0, 1) and then (1, −1, 1). "
                    + "For every positive even index and every odd index at least five, the first four coefficients "
                    + "give a strictly negative entry at index one after two iterations. "
                    + "The rows (1, 1) and (1, 2, 2, 1), of indices one and three, are nonnegative fixed points.")),
                    Paragraph(Text(
                        "For an even index 2m with m at least one, the entry at index one of the first iterate is zero "
                        + "and the entry at index two is positive. For an odd index 2m + 1 with m at least two, "
                        + "multiplication by 1 + X relates the polynomial to the preceding even row. "
                        + "The resulting second iterate at index one has the sign of 3 + 4m − 3m² − m³, which is negative."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("amdeberhan-can-moll-2011-problem-3-6"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock.Describe Definition(string name, string title, Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create("amdeberhan-can-moll-problem-36-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static readonly Formula T = F.Id("t");
    private static readonly Formula X = F.Id("X");
    private static readonly Formula I = F.Id("i");
    private static readonly Formula J = F.Id("j");
    private static readonly Formula A = F.Id("a");
    private static Formula Bracket(Formula value) => Seq(Open, value, Close);
    private static Formula Type(string name) => Seq(Mathbb, Grp(F.Id(name)));
    private static Formula At(Formula sequence, Formula index) => new Formula.Subscript(sequence, index);
    private static Formula N() => At(F.Id("N"), T);
    private static Formula Row() => At(F.Id("a"), T);
    private static Formula Pow(Formula value, Formula exponent) => new Formula.Power(value, exponent);
    private static Formula Iterate(Formula sequence) =>
        At(Bracket(Seq(Pow(F.Id("L"), J), Bracket(sequence))), I);
    private static Formula All(Formula variable, string domain, Formula body) =>
        Seq(Forall, Sp, variable, Sp, InMacro, Sp, Type(domain), Comma, Sp, body);

    private static Formula NecklaceFormula()
    {
        var onePlusX = Bracket(Seq(D(1), Plus, X));
        var quotient = new Formula.Floor(new Formula.Fraction(T, D(2)));
        var remainder = Seq(T, Sp, Operatorname, Grp(F.Id("mod")), Sp, D(2));
        var reflected = Pow(Bracket(Seq(D(1), Plus, Pow(X, D(2)))), quotient);
        var numerator = Seq(Pow(onePlusX, T), Plus, reflected, Pow(onePlusX, remainder));
        return Seq(N(), Bracket(X), Sp, Eq, Sp, new Formula.Fraction(numerator, D(2)));
    }

    private static Formula RowFormula() => Seq(
        D(0), Sp, Leq, Sp, I, Sp, Implies, Sp, At(Row(), I), Sp, Eq, Sp,
        Seq(OpenBracket, Pow(X, I), CloseBracket), N(), Bracket(X), Comma, Quad, Sp,
        I, Sp, Lt, Sp, D(0), Sp, Implies, Sp, At(Row(), I), Sp, Eq, Sp, D(0));

    private static Formula OperatorFormula() => Seq(
        At(Bracket(Seq(F.Id("L"), Bracket(A))), I), Sp, Eq, Sp,
        Pow(At(A, I), D(2)), Minus, At(A, Seq(I, Minus, D(1))), At(A, Seq(I, Plus, D(1))));

    private static Formula InfiniteFormula() => Seq(
        Operatorname, Grp(F.Id("InfinitelyLogConcave")), Bracket(A), Sp, F.Iff, Sp,
        Bracket(All(J, "N", All(I, "Z", Seq(D(0), Sp, Leq, Sp, Iterate(A))))));

    private static Formula ClaimBody() => All(T, "N", All(J, "N", All(I, "Z",
        Seq(D(0), Sp, Lt, Sp, T, Sp, Land, Sp, D(0), Sp, Leq, Sp, I, Sp, Leq, Sp, T,
            Sp, Longrightarrow, Sp, D(0), Sp, Leq, Sp, Iterate(Row())))));
}
