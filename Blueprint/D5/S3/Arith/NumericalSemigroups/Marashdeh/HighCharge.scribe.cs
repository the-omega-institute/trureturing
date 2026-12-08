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
            Paragraph(Text("A high summand at cutoff d belongs to [m+d,2m). For d = c − 2m in the mixed decomposition, the conductor determines both the cutoff for high summands and the upper bound on the mixed offset. If c ≤ 2m or L = 2m, the corresponding conductor case gives the inequality directly.")),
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
                        F.Id("Nonempty"), F.Sp, F.Open, F.Sp,
                        F.Id("Embedding"), F.Sp, F.Open, F.Sp, F.Id("remainingLifts"), F.Sp, F.Open, F.Sp, F.Id("P"), F.Sp,
                        F.Comma, F.Sp, F.Id("d"), F.Sp, F.Close, F.Sp, F.Comma, F.Sp, F.OpenBrace, F.Sp,
                        F.Id("t"), F.Sp, F.Colon, F.Sp, F.Id("Sum"), F.Sp, F.Open, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("availablePrimitives")), F.Sp,
                        F.Comma, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("dPrime")), F.Sp, F.Close, F.Sp, F.Bar, F.Sp, F.Id("IsLowTarget"), F.Sp,
                        F.Open, F.Sp, F.Id("P"), F.Sp, F.Comma, F.Sp, F.Id("d"), F.Sp, F.Comma, F.Sp,
                        F.Id("t"), F.Sp, F.Close, F.Sp, F.CloseBrace, F.Sp, F.Close, F.Sp, F.Close, F.Sp,
                        F.Rightarrow, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("type")), F.Sp, F.Le, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("edim")), F.Sp,
                        F.Minus, F.Sp, F.D(1), F.Sp, F.Plus, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("sigma"))))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For a terminal lift n = a + b with both summands in S and in [m+d,2m), one has L + m < n ≤ F + m. If a < m + (c − 2m), then a + m is a semigroup member at most F, hence at most L. This gives n < a + 2m ≤ L + m, a contradiction. The same argument applies to b. Thus increasing the cutoff to D = max(d,c − 2m) preserves the high lifts and therefore the remaining lifts. Every low target at d is still low at D, so the supplied injection transports by inclusion of the target types.")),
                    Paragraph(Text("When L > 2m, the derived bound c ≤ 2m + D limits the number of high-plus-high lifts to m − D in natural numbers. Each integer in [m+D,2m) supplies itself as an available primitive when present or a pseudo-Frobenius gap paired with 2m otherwise. These targets are outside the low target subtype at D, so the two injections combine into one charge on the decomposable terminal lifts."))), DescribeRole.Theorem))));
}
