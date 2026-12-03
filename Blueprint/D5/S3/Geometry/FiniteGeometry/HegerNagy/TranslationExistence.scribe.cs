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
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, FormulaDsl.Id("s"), Comma, FormulaDsl.Id("h"), InMacro, Sp, FormulaDsl.Id("F"),
                    Comma, Grp(Operatorname, Grp(FormulaDsl.Id("obstruction"))), Sp, Open, FormulaDsl.Id("s"),
                    Comma, FormulaDsl.Id("h"), Close, Eq, Grp(Operatorname, Grp(FormulaDsl.Id("tr"))), Sp, Open,
                    FormulaDsl.Id("h"), Slash, Open, D(1), Plus, FormulaDsl.Id("s"), Close, Caret, Grp(D(2)),
                    Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Normalize the smaller norm by the square of the relative-trace candidate."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("translationexistence-istranslationcertificate"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.IsTranslationCertificate"),
                H("Is Translation Certificate"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, FormulaDsl.Id("a"), Comma, FormulaDsl.Id("b"), InMacro, Sp, FormulaDsl.Id("F"),
                    Comma, Grp(Operatorname, Grp(FormulaDsl.Id("IsTranslationCertificate"))), Sp, Open,
                    FormulaDsl.Id("a"), Comma, FormulaDsl.Id("b"), Close, Leftrightarrow, Sp, Open,
                    Grp(Operatorname, Grp(FormulaDsl.Id("card"))), Sp, Open, Grp(Operatorname,
                    Grp(FormulaDsl.Id("spanPair"))), Sp, Open, FormulaDsl.Id("a"), Comma, FormulaDsl.Id("b"),
                    Close, Close, Eq, D(4), Land, Sp, Forall, Sp, FormulaDsl.Id("h"), InMacro, Sp,
                    Grp(Operatorname, Grp(FormulaDsl.Id("spanPair"))), Sp, Open, FormulaDsl.Id("a"), Comma,
                    FormulaDsl.Id("b"), Close, Comma, Forall, Sp, FormulaDsl.Id("k"), InMacro, Sp,
                    Grp(Operatorname, Grp(FormulaDsl.Id("spanPair"))), Sp, Open, FormulaDsl.Id("a"), Comma,
                    FormulaDsl.Id("b"), Close, Comma, D(1), Plus, FormulaDsl.Id("h"), Plus, FormulaDsl.Id("k"),
                    Neq, Sp, D(0), Land, Sp, Grp(Operatorname, Grp(FormulaDsl.Id("obstruction"))), Sp, Open,
                    FormulaDsl.Id("h"), Plus, FormulaDsl.Id("k"), Comma, FormulaDsl.Id("h"), Close, Eq, D(0),
                    Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The span has four distinct elements and every pair satisfies the nonvanishing and trace conditions."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("translationexistence-exists-translation-certificate-large"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.exists_translation_certificate_large"),
                H("Exists translation certificate large"),
                StatementSource.FromAuthor(Disp(Seq(
                    D(6, 5, 5, 3, 6), Le, Sp, Grp(Operatorname, Grp(FormulaDsl.Id("card"))), Sp, Open,
                    FormulaDsl.Id("F"), Close, Rightarrow, Sp, Exists, Sp, FormulaDsl.Id("a"), Comma,
                    FormulaDsl.Id("b"), InMacro, Sp, FormulaDsl.Id("F"), Comma, Grp(Operatorname,
                    Grp(FormulaDsl.Id("IsTranslationCertificate"))), Sp, Open, FormulaDsl.Id("a"), Comma,
                    FormulaDsl.Id("b"), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Expand the four trace indicators into sixteen character sums. A lower bound on their common solutions leaves a choice after excluding the degenerate generators."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("translationexistence-spanpair"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.spanPair"),
                H("Span Pair"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, FormulaDsl.Id("a"), Comma, FormulaDsl.Id("b"), InMacro, Sp, FormulaDsl.Id("F"),
                    Comma, Grp(Operatorname, Grp(FormulaDsl.Id("spanPair"))), Sp, Open, FormulaDsl.Id("a"),
                    Comma, FormulaDsl.Id("b"), Close, Eq, OpenBrace, D(0), Comma, FormulaDsl.Id("a"), Comma,
                    FormulaDsl.Id("b"), Comma, FormulaDsl.Id("a"), Plus, FormulaDsl.Id("b"), CloseBrace))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two generators determine four candidate subgroup elements."))),
                DescribeRole.Definition))));
}
