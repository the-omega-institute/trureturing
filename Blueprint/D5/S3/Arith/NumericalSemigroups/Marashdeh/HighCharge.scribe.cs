using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups.Marashdeh;

internal sealed class HighChargeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/NumericalSemigroups/Marashdeh/HighCharge";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "The high-summand charge separates the remaining mixed lifts.", "evidence-not-specified-by-formal-manifest"),
        H("The charge for two high summands"),
        Blocks(
            Paragraph(Text("Put d = c − 2m. A high summand belongs to [m+d,2m). Each integer in this interval supplies either itself as an available primitive or a gap pair whose second coordinate is 2m. The high-plus-high lifts occupy an interval of size m − d. The remaining lifts have a mixed decomposition, and their target restrictions separate the two injections.")),
            Describe.Lean(DescribeId.Create("remaininglift-mixed"),
                DeclarationHandle.Create(Module + ".remainingLift_mixed"), H("remainingLift mixed"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                        F.Forall, F.Sp, F.Open, F.Sp, F.Id("S"), F.Sp, F.Colon, F.Sp, F.Id("AddSubmonoid"), F.Sp,
                        F.Open, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Sp, F.Close, F.Sp, F.Close, F.Sp, F.Open, F.Sp,
                        F.Id("P"), F.Sp, F.Colon, F.Sp, F.Id("Parameters"), F.Sp, F.Open, F.Sp, F.Id("S"), F.Sp,
                        F.Close, F.Sp, F.Close, F.Sp, F.Comma, F.Sp, F.Forall, F.Sp, F.Open, F.Sp,
                        F.Id("d"), F.Sp, F.Comma, F.Sp, F.Id("n"), F.Sp, F.Colon, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Sp,
                        F.Close, F.Sp, F.Comma, F.Sp, F.Open, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("conductor")), F.Sp, F.Eq, F.Sp,
                        F.D(2), F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("m")), F.Sp, F.Plus, F.Sp, F.Id("d"), F.Sp, F.Land, F.Sp,
                        F.Seq(F.Id("P"), F.Dot, F.Id("conductor")), F.Sp, F.Le, F.Sp, F.D(3), F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("m")), F.Sp, F.Land, F.Sp,
                        F.Id("n"), F.Sp, F.InMacro, F.Sp, F.Id("remainingLifts"), F.Sp, F.Open, F.Sp, F.Id("P"), F.Sp,
                        F.Comma, F.Sp, F.Id("d"), F.Sp, F.Close, F.Sp, F.Close, F.Sp, F.Rightarrow, F.Sp,
                        F.Exists, F.Sp, F.Open, F.Sp, F.Id("i"), F.Sp, F.Comma, F.Sp, F.Id("p"), F.Sp,
                        F.Comma, F.Sp, F.Id("q"), F.Sp, F.Colon, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Sp, F.Close, F.Sp,
                        F.Comma, F.Sp, F.Id("n"), F.Sp, F.Eq, F.Sp, F.D(3), F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("m")), F.Sp,
                        F.Plus, F.Sp, F.Id("i"), F.Sp, F.Land, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("last")), F.Sp, F.Lt, F.Sp,
                        F.D(2), F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("m")), F.Sp, F.Plus, F.Sp, F.Id("i"), F.Sp, F.Land, F.Sp,
                        F.Id("i"), F.Sp, F.Lt, F.Sp, F.Id("d"), F.Sp, F.Land, F.Sp, F.Id("i"), F.Sp,
                        F.Eq, F.Sp, F.Id("p"), F.Sp, F.Plus, F.Sp, F.Id("q"), F.Sp, F.Land, F.Sp,
                        F.Seq(F.Id("P"), F.Dot, F.Id("m")), F.Sp, F.Plus, F.Sp, F.Id("p"), F.Sp, F.InMacro, F.Sp, F.Id("S"), F.Sp,
                        F.Land, F.Sp, F.D(2), F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("m")), F.Sp, F.Plus, F.Sp, F.Id("q"), F.Sp,
                        F.InMacro, F.Sp, F.Id("S"), F.Sp, F.Land, F.Sp, F.D(2), F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("m")), F.Sp,
                        F.Plus, F.Sp, F.Id("p"), F.Sp, F.Le, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("last")), F.Sp, F.Land, F.Sp,
                        F.D(2), F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("m")), F.Sp, F.Plus, F.Sp, F.Id("q"), F.Sp, F.Le, F.Sp,
                        F.Seq(F.Id("P"), F.Dot, F.Id("last"))))),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("conjecture49-of-remainingcharge"),
                DeclarationHandle.Create(Module + ".conjecture49_of_remainingCharge"), H("conjecture49 of remainingCharge"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                        F.Forall, F.Sp, F.Open, F.Sp, F.Id("S"), F.Sp, F.Colon, F.Sp, F.Id("AddSubmonoid"), F.Sp,
                        F.Open, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Sp, F.Close, F.Sp, F.Close, F.Sp, F.Open, F.Sp,
                        F.Id("P"), F.Sp, F.Colon, F.Sp, F.Id("Parameters"), F.Sp, F.Open, F.Sp, F.Id("S"), F.Sp,
                        F.Close, F.Sp, F.Close, F.Sp, F.Comma, F.Sp, F.Forall, F.Sp, F.Open, F.Sp,
                        F.Id("d"), F.Sp, F.Colon, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Sp, F.Close, F.Sp, F.Comma, F.Sp,
                        F.Open, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("conductor")), F.Sp, F.Eq, F.Sp, F.D(2), F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("m")), F.Sp,
                        F.Plus, F.Sp, F.Id("d"), F.Sp, F.Land, F.Sp, F.D(2), F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("m")), F.Sp,
                        F.Lt, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("last")), F.Sp, F.Land, F.Sp, F.Id("Nonempty"), F.Sp, F.Open, F.Sp,
                        F.Id("Embedding"), F.Sp, F.Open, F.Sp, F.Id("remainingLifts"), F.Sp, F.Open, F.Sp, F.Id("P"), F.Sp,
                        F.Comma, F.Sp, F.Id("d"), F.Sp, F.Close, F.Sp, F.Comma, F.Sp, F.OpenBrace, F.Sp,
                        F.Id("t"), F.Sp, F.Colon, F.Sp, F.Id("Sum"), F.Sp, F.Open, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("availablePrimitives")), F.Sp,
                        F.Comma, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("dPrime")), F.Sp, F.Close, F.Sp, F.Bar, F.Sp, F.Id("IsLowTarget"), F.Sp,
                        F.Open, F.Sp, F.Id("P"), F.Sp, F.Comma, F.Sp, F.Id("d"), F.Sp, F.Comma, F.Sp,
                        F.Id("t"), F.Sp, F.Close, F.Sp, F.CloseBrace, F.Sp, F.Close, F.Sp, F.Close, F.Sp,
                        F.Close, F.Sp, F.Rightarrow, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("type")), F.Sp, F.Le, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("edim")), F.Sp,
                        F.Minus, F.Sp, F.D(1), F.Sp, F.Plus, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("sigma"))))),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets."))), DescribeRole.Theorem))));
}
