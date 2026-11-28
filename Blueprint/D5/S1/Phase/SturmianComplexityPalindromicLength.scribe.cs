using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Phase;

internal sealed class SturmianComplexityPalindromicLengthDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() =>
        DocumentDefinition.Create(ScribeNode.Create(
            "The bounded-type logarithmic lower bound under the factor-complexity definition of Sturmian words.",
            H("Logarithmic Palindromic Length from Sturmian Complexity"),
            Blocks(
                Describe.Lean(
                    DescribeId.Create("max-factor-palindromic-length"),
                    DeclarationHandle.Create("D5/S1/Phase/SturmianComplexityPalindromicLength.maxFactorPalindromicLength"),
                    H("Maximum factor palindromic length"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(F.Id("u"), Colon, Naturals, To, Named("Bool"))),
                        Parenthesized(Seq(F.Id("n"), Colon, Naturals)), Comma, Named("maxFactorPalindromicLength"),
                        Parenthesized(Seq(F.Id("u"), Comma, F.Id("n"))), Eq, Max, Underscore, Grp(Seq(F.Id("v"), InMacro,
                        Named("wordFactorSet"), Parenthesized(Seq(F.Id("u"), Comma, F.Id("n"))))), Named("PL"),
                        Parenthesized(Seq(Named("List"), Dot, Named("ofFn"), Parenthesized(F.Id("v"))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The finite factor set is nonempty because the prefix is one of its members. List.ofFn reads the full factor in order."))),
                    DescribeRole.Definition),
                Describe.Lean(
                    DescribeId.Create("characteristic-language-frequent-bound"),
                    DeclarationHandle.Create("D5/S1/Phase/SturmianComplexityPalindromicLength.frequently_log_lt_of_characteristic_language"),
                    H("Arbitrarily large logarithmic witnesses"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("B"), Colon, Naturals)),
                        Parenthesized(Seq(F.Id("u"), Colon, Naturals, To, Named("Bool"))), Comma, Named("Irrational"),
                        Parenthesized(Alpha), Longrightarrow, D(0), Lt, Alpha, Longrightarrow, Alpha, Lt, D(1),
                        Longrightarrow, Named("BoundedPartialQuotients"), Parenthesized(Seq(Alpha, Comma, F.Id("B"))),
                        Longrightarrow, Parenthesized(Seq(Forall, Parenthesized(Seq(F.Id("n"), Colon, Naturals)), Comma,
                        Named("wordFactorSet"), Parenthesized(Seq(F.Id("u"), Comma, F.Id("n"))), Eq,
                        Named("wordFactorSet"), Parenthesized(Seq(Named("lowerMechanicalWord"), Parenthesized(Seq(Alpha,
                        Comma, Alpha)), Comma, F.Id("n"))))), Longrightarrow, Forall, Parenthesized(Seq(F.Id("c"), Colon,
                        Reals)), Comma, D(0), Leq, Sp, F.Id("c"), Longrightarrow, Sp, F.Id("c"), Lt, Frac, Grp(D(1)), Grp(Seq(D(6,
                        4), Pi, Named("ln"), Parenthesized(Seq(F.Id("B"), Plus, D(1))))), Longrightarrow, Forall,
                        Parenthesized(Seq(F.Id("N"), Colon, Naturals)), Comma, Exists, Parenthesized(Seq(F.Id("n"), Colon,
                        Naturals)), Comma, F.Id("N"), Leq, Sp, F.Id("n"), Land, D(2), Leq, Sp, F.Id("n"), Land, Sp, F.Id("c"), Lt,
                        Frac, Grp(Seq(Named("maxFactorPalindromicLength"), Parenthesized(Seq(F.Id("u"), Comma,
                        F.Id("n"))))), Grp(Seq(Named("ln"), Parenthesized(F.Id("n"))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text(
                        "The characteristic witnesses occur in any word with the characteristic factor language. Their length is bounded by four times the corresponding continuant denominator, which grows at most exponentially when the partial quotients are bounded."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("characteristic-language-limsup-bound"),
                    DeclarationHandle.Create("D5/S1/Phase/SturmianComplexityPalindromicLength.log_limsup_lower_bound_of_characteristic_language"),
                    H("Limsup bound from characteristic-language equality"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("B"), Colon, Naturals)),
                        Parenthesized(Seq(F.Id("u"), Colon, Naturals, To, Named("Bool"))), Comma, Named("Irrational"),
                        Parenthesized(Alpha), Longrightarrow, D(0), Lt, Alpha, Longrightarrow, Alpha, Lt, D(1),
                        Longrightarrow, Named("BoundedPartialQuotients"), Parenthesized(Seq(Alpha, Comma, F.Id("B"))),
                        Longrightarrow, Parenthesized(Seq(Forall, Parenthesized(Seq(F.Id("n"), Colon, Naturals)), Comma,
                        Named("wordFactorSet"), Parenthesized(Seq(F.Id("u"), Comma, F.Id("n"))), Eq,
                        Named("wordFactorSet"), Parenthesized(Seq(Named("lowerMechanicalWord"), Parenthesized(Seq(Alpha,
                        Comma, Alpha)), Comma, F.Id("n"))))), Longrightarrow, D(0), Lt, Frac, Grp(D(1)), Grp(Seq(D(6, 4),
                        Pi, Named("ln"), Parenthesized(Seq(F.Id("B"), Plus, D(1))))), Land, Frac, Grp(D(1)), Grp(Seq(D(6,
                        4), Pi, Named("ln"), Parenthesized(Seq(F.Id("B"), Plus, D(1))))), Leq, Named("limsup"), Underscore,
                        Grp(Seq(F.Id("n"), To, Infty)), Frac, Grp(Seq(Named("maxFactorPalindromicLength"),
                        Parenthesized(Seq(F.Id("u"), Comma, F.Id("n"))))), Grp(Seq(Named("ln"), Parenthesized(F.Id("n"))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text(
                        "The existence of arbitrarily large witnesses for each constant below the bound implies that the extended-real limsup is at least the bound."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("complexity-log-limsup-bound"),
                    DeclarationHandle.Create("D5/S1/Phase/SturmianComplexityPalindromicLength.sturmian_complexity_log_limsup_lower_bound"),
                    H("Conjecture 6 using the factor-complexity premise"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Forall, Parenthesized(Seq(Alpha, Colon, Reals)), Parenthesized(Seq(F.Id("B"), Colon, Naturals)),
                        Parenthesized(Seq(F.Id("u"), Colon, Naturals, To, Named("Bool"))), Comma,
                        Named("BoundedPartialQuotients"), Parenthesized(Seq(Alpha, Comma, F.Id("B"))), Longrightarrow,
                        Parenthesized(Seq(Lim, Underscore, Grp(Seq(F.Id("n"), To, Infty)), Frac,
                        Grp(Seq(Named("factorTrueCount"), Parenthesized(Seq(F.Id("u"), Comma, D(0), Comma, F.Id("n"))))),
                        Grp(F.Id("n")), Eq, Alpha)), Longrightarrow, Parenthesized(Seq(Forall, Parenthesized(Seq(F.Id("n"),
                        Colon, Naturals)), Comma, Lvert, Named("wordFactorSet"), Parenthesized(Seq(F.Id("u"), Comma,
                        F.Id("n"))), Rvert, Eq, F.Id("n"), Plus, D(1))), Longrightarrow, D(0), Lt, Frac, Grp(D(1)),
                        Grp(Seq(D(6, 4), Pi, Named("ln"), Parenthesized(Seq(F.Id("B"), Plus, D(1))))), Land, Frac,
                        Grp(D(1)), Grp(Seq(D(6, 4), Pi, Named("ln"), Parenthesized(Seq(F.Id("B"), Plus, D(1))))), Leq,
                        Named("limsup"), Underscore, Grp(Seq(F.Id("n"), To, Infty)), Frac,
                        Grp(Seq(Named("maxFactorPalindromicLength"), Parenthesized(Seq(F.Id("u"), Comma, F.Id("n"))))),
                        Grp(Seq(Named("ln"), Parenthesized(F.Id("n"))))))),
                    AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Automata/ambrozpelantova2018palindromiclength")),
                    Blocks(Paragraph(Text(
                        "A one-sided binary word with n + 1 factors of every length and true-letter frequency α has the characteristic language at α. When all positive-index partial quotients exist and are bounded by B, the slope is irrational and the logarithmic limsup of maximum factor palindromic length is at least 1/(64π log(B + 1)), which is positive."))),
                    DescribeRole.Theorem,
                    openProblemResolutionClaim: new OpenProblemResolutionClaim(
                        ProblemSlugRef.Create("ambroz-pelantova-2018-sturmian-palindromic-length"),
                        ResolutionKind.Proved)))));

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));
}
