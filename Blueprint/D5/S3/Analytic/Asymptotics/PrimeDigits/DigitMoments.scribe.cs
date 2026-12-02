using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics.PrimeDigits;

internal sealed class DigitMomentsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Asymptotics/PrimeDigits/DigitMoments";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/hyman2026leadingdigitsprimes");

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
        Seq(Forall, Sp, F.Id("N"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R"))), Comma, Sp, Seq(Forall, Sp,
            F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N"))), Comma, Sp, Seq(Seq(Seq(D(1), Sp, Leq, Sp,
            F.Id("N")), Sp, Land, Sp, Seq(D(1), Sp, Leq, Sp, F.Id("d"), Sp, Leq, Sp, D(9))), Sp, Longrightarrow,
            Sp, new Formula.Aligned([Seq(Seq(Int, Underscore, Grp(D(0)), Caret, Grp(D(1)), Sp, new
            Formula.Apply(new Formula.Subscript(F.Id("w"), F.Id("d")), [Seq(F.Id("N"), Sp, Cdot, Sp,
            F.Id("u"))]), Sp, F.Id("d"), F.Id("u")), Sp, Eq, Sp, new Formula.Apply(new
            Formula.Subscript(F.Id("P"), F.Id("d")), [new Formula.Apply(F.Id("eta"), [F.Id("N")])])), Seq(Land,
            Sp, Seq(Seq(Seq(Int, Underscore, Grp(D(0)), Caret, Grp(D(1)), Sp, Seq(new Formula.Apply(new
            Formula.Subscript(F.Id("w"), F.Id("d")), [Seq(F.Id("N"), Sp, Cdot, Sp, F.Id("u"))]), Sp, Cdot, Sp,
            Seq(Open, Minus, Seq(Log, Open, F.Id("u"), Close), Close)), Sp, F.Id("d"), F.Id("u")), Sp, Minus,
            Sp, new Formula.Apply(new Formula.Subscript(F.Id("P"), F.Id("d")), [new Formula.Apply(F.Id("eta"),
            [F.Id("N")])])), Sp, Eq, Sp, Seq(new Formula.Apply(new Formula.Subscript(Phi, F.Id("d")), [new
            Formula.Apply(F.Id("eta"), [F.Id("N")])]), Sp, Cdot, Sp, Seq(Log, Open, D(1, 0), Close))))]))));
}
