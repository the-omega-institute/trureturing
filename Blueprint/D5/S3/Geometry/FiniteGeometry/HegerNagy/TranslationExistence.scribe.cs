using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.HegerNagy;

internal sealed class TranslationExistenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four trace constraints give a four-element subgroup whose norm arc is disjoint from its unit translate.",
        H("Translation data over large finite fields"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("translationexistence-obstruction"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.obstruction"),
                H("Obstruction"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("CharTwoFields"), Comma, Sp, Forall, Sp,
                    V("s"), Comma, Sp, V("h"), InMacro, Sp, V("F"), Comma, Sp, App(Named("obstruction"),
                    V("s"), V("h")), Eq, App(Named("tr"), Seq(V("h"), Slash, Parenthesized(Seq(D(1), Plus,
                    V("s"))), Caret, Grp(D(2)))), InMacro, Sp, App(V("GF"), D(2))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Normalize the smaller norm by the square of the relative-trace candidate."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("translationexistence-istranslationcertificate"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.IsTranslationCertificate"),
                H("Is Translation Certificate"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("CharTwoFields"), Comma, Sp, Forall, Sp,
                    V("a"), Comma, Sp, V("b"), InMacro, Sp, V("F"), Comma, Sp,
                    App(Named("IsTranslationCertificate"), V("a"), V("b")), Sp, Leftrightarrow, Sp,
                    Parenthesized(Seq(App(Named("finsetCard"), App(Named("spanPair"), V("a"), V("b"))), Eq,
                    D(4), Sp, Land, Sp, Parenthesized(Seq(Forall, Sp, V("h"), InMacro, Sp,
                    App(Named("spanPair"), V("a"), V("b")), Comma, Sp, Forall, Sp, V("k"), InMacro, Sp,
                    App(Named("spanPair"), V("a"), V("b")), Comma, Sp, D(1), Plus, V("h"), Plus, V("k"), Neq,
                    Sp, D(0), Sp, Land, Sp, App(Named("obstruction"), Seq(V("h"), Plus, V("k")), V("h")), Eq,
                    D(0)))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The span has four distinct elements and every pair satisfies the nonvanishing and trace conditions."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("translationexistence-exists-translation-certificate-large"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.exists_translation_certificate_large"),
                H("Exists translation certificate large"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteCharTwoFields"), Comma, Sp, D(6, 5, 5,
                    3, 6), Le, Sp, App(Named("fintypeCard"), V("F")), Sp, Rightarrow, Sp,
                    Parenthesized(Seq(Exists, Sp, V("a"), Comma, Sp, V("b"), InMacro, Sp, V("F"), Comma, Sp,
                    App(Named("IsTranslationCertificate"), V("a"), V("b"))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Expand the four trace indicators into sixteen character sums. A lower bound on their common solutions leaves a choice after excluding the degenerate generators."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("translationexistence-spanpair"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.spanPair"),
                H("Span Pair"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("Fields"), Comma, Sp, Forall, Sp, V("a"),
                    Comma, Sp, V("b"), InMacro, Sp, V("F"), Comma, Sp, App(Named("spanPair"), V("a"), V("b")),
                    InMacro, Sp, App(Named("Finsets"), V("F")), Sp, Land, Sp, App(Named("spanPair"), V("a"),
                    V("b")), Eq, OpenBrace, D(0), Comma, Sp, V("a"), Comma, Sp, V("b"), Comma, Sp, V("a"),
                    Plus, V("b"), CloseBrace))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The braces form a finite set in F. Repeated entries are counted once."))),
                DescribeRole.Definition))));
    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Named(string name) => Seq(Operatorname, Grp(V(name)));
    private static Formula App(Formula function, params Formula[] arguments) => new Formula.Apply(function, [.. arguments]);
    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);
}
