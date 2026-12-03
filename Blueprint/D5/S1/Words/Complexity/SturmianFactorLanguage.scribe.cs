using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Complexity;

internal sealed class SturmianFactorLanguageDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() =>
        DocumentDefinition.Create(ScribeNode.Create(
            "Factor complexity and true-letter frequency determine a Sturmian language.",
            H("Characteristic Factor Language"),
            Blocks(
                Describe.Lean(
                    DescribeId.Create("characteristic-factor-language"),
                    DeclarationHandle.Create("D5/S1/Words/Complexity/SturmianFactorLanguage.characteristic_factor_language_of_complexity"),
                    H("All factors occur in the characteristic word"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("u"), Colon, Naturals, To,
                        Named("Bool"))), Comma, Named("Irrational"), Parenthesized(Alpha), Longrightarrow, D(0), Lt, Alpha,
                        Longrightarrow, Alpha, Lt, D(1), Longrightarrow, Parenthesized(Seq(Lim, Underscore,
                        Grp(Seq(F.Id("n"), To, Infty)), Frac, Grp(Seq(Named("factorTrueCount"),
                        Parenthesized(Seq(F.Id("u"), Comma, D(0), Comma, F.Id("n"))))), Grp(F.Id("n")), Eq, Alpha)),
                        Longrightarrow, Parenthesized(Seq(Forall, Parenthesized(Seq(F.Id("n"), Colon, Naturals)), Comma,
                        Lvert, Named("wordFactorSet"), Parenthesized(Seq(F.Id("u"), Comma, F.Id("n"))), Rvert, Eq, F.Id("n"),
                        Plus, D(1))), Longrightarrow, Parenthesized(Seq(Forall, Parenthesized(Seq(F.Id("n"), Colon,
                        Naturals)), Comma, Named("wordFactorSet"), Parenthesized(Seq(F.Id("u"), Comma, F.Id("n"))), Eq,
                        Named("wordFactorSet"), Parenthesized(Seq(Named("lowerMechanicalWord"), Parenthesized(Seq(Alpha,
                        Comma, Alpha)), Comma, F.Id("n")))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text(
                        "Let α be irrational with 0 < α < 1. A one-sided binary word with true-letter "
                        + "frequency α and exactly n + 1 factors at every length n has the same factors "
                        + "as the characteristic lower mechanical word of slope α. Balance bounds each "
                        + "window count within one of its length times α. Thus the two languages are "
                        + "jointly balanced. Distinct right-special factors of the same length would "
                        + "give two windows with the same interior and opposite repeated end letters. "
                        + "This rules out a new extension at each length, using the right-special "
                        + "factor already present in the characteristic word."))),
                    DescribeRole.Theorem))));

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));
}
