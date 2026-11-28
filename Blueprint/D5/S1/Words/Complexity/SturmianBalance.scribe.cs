using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Complexity;

internal sealed class SturmianBalanceDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef MorseHedlund =
        LibraryNoteRef.Create("D5/L/Words/morsehedlund1940symbolic");

    public DocumentDefinition Create() =>
        DocumentDefinition.Create(ScribeNode.Create(
            "A binary infinite word of factor complexity n + 1 is balanced.",
            H("Balance from Sturmian Factor Complexity"),
            Blocks(
                Describe.Lean(
                    DescribeId.Create("factor-true-count"),
                    DeclarationHandle.Create("D5/S1/Words/Complexity/SturmianBalance.factorTrueCount"),
                    H("True-letter count of a factor"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(F.Id("u"), Colon, Naturals, To, Named("Bool"))),
                        Parenthesized(Seq(F.Id("i"), Sp, F.Id("n"), Colon, Naturals)), Comma, Named("factorTrueCount"),
                        Parenthesized(Seq(F.Id("u"), Comma, F.Id("i"), Comma, F.Id("n"))), Eq, Sum, Underscore,
                        Grp(Seq(D(0), Leq, Sp, F.Id("k"), Lt, F.Id("n"))), Bracketed(Seq(Mathbf, Grp(D(1)), Underscore,
                        Grp(Seq(F.Id("u"), Parenthesized(Seq(F.Id("i"), Plus, F.Id("k"))), Eq, Named("true")))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The indicator is one for true and zero for false. The empty factor has count zero."))),
                    DescribeRole.Definition),
                Describe.Lean(
                    DescribeId.Create("balance-from-factor-complexity"),
                    DeclarationHandle.Create("D5/S1/Words/Complexity/SturmianBalance.balanced_of_factor_complexity"),
                    H("Equal-length factors differ by at most one true letter"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(F.Id("u"), Colon, Naturals, To, Named("Bool"))), Comma,
                        Parenthesized(Seq(Forall, Parenthesized(Seq(F.Id("n"), Colon, Naturals)), Comma, Lvert,
                        Named("wordFactorSet"), Parenthesized(Seq(F.Id("u"), Comma, F.Id("n"))), Rvert, Eq, F.Id("n"), Plus,
                        D(1))), Longrightarrow, Forall, Parenthesized(Seq(F.Id("i"), Sp, F.Id("j"), Sp, F.Id("n"), Colon,
                        Naturals)), Comma, Lvert, Named("factorTrueCount"), Parenthesized(Seq(F.Id("u"), Comma, F.Id("i"),
                        Comma, F.Id("n"))), Minus, Named("factorTrueCount"), Parenthesized(Seq(F.Id("u"), Comma, F.Id("j"),
                        Comma, F.Id("n"))), Rvert, Leq, D(1)))),
                    AssessedProvenance.FromLiterature(MorseHedlund),
                    Blocks(Paragraph(Text(
                        "For a one-sided infinite word over the binary alphabet, assume there are exactly "
                        + "n + 1 distinct length-n factors for every natural n. Any two equal-length "
                        + "factors then have true-letter counts differing by at most one. "
                        + "A shortest unbalanced pair must have the form 0w0 and 1w1 with w a palindrome. "
                        + "Every factor occurs in every tail. The complexity count makes w the unique factor "
                        + "of its length with two right extensions. Between consecutive occurrences of w, "
                        + "the intervening factors of that length are distinct, which bounds the return "
                        + "length by the length of w plus one. Palindromicity then identifies the letter "
                        + "following the first copy with the one preceding the second. Moving between the "
                        + "two kinds of right extension in both directions forces both mixed factors, "
                        + "making 0w and 1w right-special at the next length."))),
                    DescribeRole.Theorem))));

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Bracketed(Formula value) => Seq(OpenBracket, value, CloseBracket);
    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
}
