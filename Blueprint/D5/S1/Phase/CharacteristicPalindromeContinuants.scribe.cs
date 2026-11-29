using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Phase;

internal sealed class CharacteristicPalindromeContinuantsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() =>
        DocumentDefinition.Create(ScribeNode.Create(
            "Growth, approximation, and coprimality for the computed continued-fraction convergents.",
            H("Characteristic Palindrome Continuants"),
            Blocks(
                Describe.Lean(
                    DescribeId.Create("convergent-denominator"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeContinuants.convergentDenominator"),
                    H("Computed convergent denominator"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("k"), Colon, Naturals)),
                        Comma, Named("convergentDenominator"), Parenthesized(Seq(Alpha, Comma, F.Id("k"))), Eq,
                        Named("Nat"), Dot, Named("floor"), Parenthesized(Seq(Bracketed(Seq(Named("GenContFract"), Dot,
                        Named("of"), Parenthesized(Alpha))), Dot, Named("dens"), Parenthesized(F.Id("k"))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The natural-valued floor is applied to the Mathlib denominator."))),
                    DescribeRole.Definition),
                Describe.Lean(
                    DescribeId.Create("convergent-numerator"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeContinuants.convergentNumerator"),
                    H("Computed convergent numerator"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("k"), Colon, Naturals)),
                        Comma, Named("convergentNumerator"), Parenthesized(Seq(Alpha, Comma, F.Id("k"))), Eq, Named("Int"),
                        Dot, Named("floor"), Parenthesized(Seq(Bracketed(Seq(Named("GenContFract"), Dot, Named("of"),
                        Parenthesized(Alpha))), Dot, Named("nums"), Parenthesized(F.Id("k"))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The integer-valued floor is applied to the Mathlib numerator."))),
                    DescribeRole.Definition),
                Describe.Lean(
                    DescribeId.Create("bounded-partial-quotients"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeContinuants.BoundedPartialQuotients"),
                    H("Bounded positive-index partial quotients"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("B"), Colon, Naturals)),
                        Comma, Named("BoundedPartialQuotients"), Parenthesized(Seq(Alpha, Comma, F.Id("B"))), Iff,
                        Bracketed(Seq(Forall, Parenthesized(Seq(F.Id("k"), Colon, Naturals)), Comma, Exists,
                        Parenthesized(Seq(F.Id("a"), Colon, Naturals)), Comma, D(1), Leq, Sp, F.Id("a"), Land, Sp, F.Id("a"), Leq, Sp,
                        F.Id("B"), Land, Bracketed(Seq(Named("GenContFract"), Dot, Named("of"), Parenthesized(Alpha))),
                        Dot, F.Id("s"), Underscore, Grp(F.Id("k")), Eq,
                        Named("some"), Parenthesized(Seq(Langle, D(1), Comma, F.Id("a"), Rangle))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The subscript on s denotes optional lookup (s.get? k). Stream index k stores the pair with numerator one and denominator a at continued-fraction position k + 1."))),
                    DescribeRole.Definition),
                Describe.Lean(
                    DescribeId.Create("pinned-convergent-bezout"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeContinuants.pinned_convergent_bezout"),
                    H("Convergent Bézout identity"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("k"), Colon, Naturals)),
                        Comma, Named("Irrational"), Parenthesized(Alpha), Longrightarrow, Exists,
                        Parenthesized(Seq(F.Id("u"), Sp, F.Id("v"), Colon, Integers)), Comma, F.Id("u"), Bracketed(Seq(Minus,
                        Named("convergentNumerator"), Parenthesized(Seq(Alpha, Comma, F.Id("k"))))), Plus, F.Id("v"),
                        Named("convergentDenominator"), Parenthesized(Seq(Alpha, Comma, F.Id("k"))), Eq, D(1)))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The adjacent determinant supplies integer coefficients. The sign on the numerator matches the rotation-grid argument."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("pinned-convergent-bounds"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeContinuants.pinned_convergent_bounds"),
                    H("Convergent bounds for the score"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Comma, Named("Irrational"), Parenthesized(Alpha),
                        Longrightarrow, Named("ConvergentBounds"), Parenthesized(Seq(Alpha, Comma,
                        Named("convergentNumerator"), Parenthesized(Alpha), Comma, Named("convergentDenominator"),
                        Parenthesized(Alpha)))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text(
                        "Irrationality keeps the continued-fraction stream from terminating. The integral continuant recurrence gives a denominator of one at index zero, monotonicity, two-step doubling, and a denominator of at least thirteen at index six. The adjacent continuant determinant and the signed convergent errors give both approximation bounds."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("pinned-denominator-growth-bound"),
                    DeclarationHandle.Create("D5/S1/Phase/CharacteristicPalindromeContinuants.pinned_denominator_le_pow"),
                    H("Denominator bound for bounded partial quotients"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("B"), Sp, F.Id("k"), Colon,
                        Naturals)), Comma, Named("Irrational"), Parenthesized(Alpha), Longrightarrow,
                        Named("BoundedPartialQuotients"), Parenthesized(Seq(Alpha, Comma, F.Id("B"))), Longrightarrow,
                        Named("convergentDenominator"), Parenthesized(Seq(Alpha, Comma, F.Id("k"))), Leq,
                        Parenthesized(Seq(F.Id("B"), Plus, D(1))), Caret, Grp(F.Id("k"))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text(
                        "Stream index k represents the partial quotient a_(k+1). With each coefficient at most B, monotonicity and the recurrence bound the next denominator by (B + 1) times the current denominator."))),
                    DescribeRole.Theorem))));

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Bracketed(Formula value) => Seq(OpenBracket, value, CloseBracket);
    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Integers => Seq(Mathbb, Grp(F.Id("Z")));
    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));
}
