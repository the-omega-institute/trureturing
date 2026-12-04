using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics.PrimeDigits;

internal sealed class DigitMomentsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Asymptotics/PrimeDigits/DigitMoments";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Digit/hyman2026leadingdigitsprimes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The weight is the indicator of digit d. Scaling by the decade leaves the digit condition invariant. The complete decades contribute a geometric sum and a geometrically weighted logarithmic moment. The final partial interval gives the indicators in Hyman's equations (3) and (4).",
        H("Leading-digit moment identities"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("prime-digits-digitmoments"),
                DeclarationHandle.Create(Module + ".scaled_moments"),
                H("Leading-digit moment identities"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The weight is the indicator of digit d. Scaling by the decade leaves the digit condition invariant. The complete decades contribute a geometric sum and a geometrically weighted logarithmic moment. The final partial interval gives the indicators in Hyman's equations (3) and (4).")),
                    Paragraph(Text("The zeroth moment is P. Subtracting it from the first moment with weight -log(u) gives Phi times log(10)."))),
                DescribeRole.Theorem))));

    private static Formula Statement() =>
        Seq(Seq(Seq(Forall, Sp, F.Id("N"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma,
        Sp), Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma,
        Sp), Seq(Seq(Seq(D(1), Sp, Leq, Sp, F.Id("N")), Sp, Land, Sp, Seq(Seq(D(1), Sp, Leq, Sp,
        F.Id("d")), Sp, Land, Sp, Seq(F.Id("d"), Sp, Leq, Sp, D(9)))), Sp, Longrightarrow, Sp,
        Seq(Parenthesized(Seq(Seq(Int, Underscore, Grp(D(0)), Caret, Grp(D(1)), Sp, new
        Formula.Apply(Seq(Operatorname, Grp(F.Id("weight"))), [F.Id("d"), Seq(F.Id("N"), Sp, Cdot,
        Sp, F.Id("u"))]), Sp, F.Id("d"), F.Id("u")), Sp, Eq, Sp, new Formula.Apply(F.Id("P"),
        [F.Id("d"), new Formula.Apply(Seq(Operatorname, Grp(F.Id("eta"))), [F.Id("N")])]))), Sp,
        Land, Sp, Parenthesized(Seq(Seq(Seq(Int, Underscore, Grp(D(0)), Caret, Grp(D(1)), Sp,
        Seq(new Formula.Apply(Seq(Operatorname, Grp(F.Id("weight"))), [F.Id("d"), Seq(F.Id("N"),
        Sp, Cdot, Sp, F.Id("u"))]), Sp, Cdot, Sp, Parenthesized(Seq(Minus, new Formula.Apply(Log,
        [F.Id("u")])))), Sp, F.Id("d"), F.Id("u")), Sp, Minus, Sp, new Formula.Apply(F.Id("P"),
        [F.Id("d"), new Formula.Apply(Seq(Operatorname, Grp(F.Id("eta"))), [F.Id("N")])])), Sp, Eq,
        Sp, Seq(new Formula.Apply(Phi, [F.Id("d"), new Formula.Apply(Seq(Operatorname,
        Grp(F.Id("eta"))), [F.Id("N")])]), Sp, Cdot, Sp, new Formula.Apply(Log, [D(1, 0)])))))));

    private static Formula Parenthesized(Formula formula) => Seq(Open, formula, Close);
}
