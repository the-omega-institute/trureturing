using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups.Marashdeh;

internal sealed class WideChargeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/NumericalSemigroups/Marashdeh/WideCharge";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Wide offset pairs give an injective charge with bounded coordinates.", "evidence-not-specified-by-formal-manifest"),
        H("Injective pairs for wide offset data"),
        Blocks(
            Paragraph(Text("In the wide case the maximum first offset a satisfies d ≤ 2a. The last second-layer offset is a + k with k > 0. Pair coordinates recover the source offset and satisfy the strict inequality needed to place the second coordinate below the last member.")),
            Describe.Lean(DescribeId.Create("exists-injective-pair-charge"),
                DeclarationHandle.Create(Module + ".exists_injective_pair_charge"), H("exists injective pair charge"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                        F.Forall, F.Sp, F.Open, F.Sp, F.Id("D"), F.Sp, F.Colon, F.Sp, F.Id("WideOffsets"), F.Sp,
                        F.Close, F.Sp, F.Comma, F.Sp, F.Exists, F.Sp, F.Open, F.Sp, F.Id("A"), F.Sp,
                        F.Colon, F.Sp, F.OpenBrace, F.Sp, F.Id("x"), F.Sp, F.Colon, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Sp,
                        F.Bar, F.Sp, F.Id("NeedsPair"), F.Sp, F.Open, F.Sp, F.Id("D"), F.Sp, F.Comma, F.Sp,
                        F.Id("x"), F.Sp, F.Close, F.Sp, F.CloseBrace, F.Sp, F.To, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Sp,
                        F.Times, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Sp, F.Close, F.Sp, F.Comma, F.Sp, F.Open, F.Sp,
                        F.Forall, F.Sp, F.Open, F.Sp, F.Id("x"), F.Sp, F.Colon, F.Sp, F.OpenBrace, F.Sp,
                        F.Id("x"), F.Sp, F.Colon, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Sp, F.Bar, F.Sp, F.Id("NeedsPair"), F.Sp,
                        F.Open, F.Sp, F.Id("D"), F.Sp, F.Comma, F.Sp, F.Id("x"), F.Sp, F.Close, F.Sp,
                        F.CloseBrace, F.Sp, F.Close, F.Sp, F.Comma, F.Sp, F.Id("ValidPair"), F.Sp, F.Open, F.Sp,
                        F.Id("D"), F.Sp, F.Comma, F.Sp, F.Id("A"), F.Sp, F.Open, F.Sp, F.Id("x"), F.Sp,
                        F.Close, F.Sp, F.Dot, F.Sp, F.D(1), F.Sp, F.Comma, F.Sp, F.Id("A"), F.Sp,
                        F.Open, F.Sp, F.Id("x"), F.Sp, F.Close, F.Sp, F.Dot, F.Sp, F.D(2), F.Sp,
                        F.Close, F.Sp, F.Close, F.Sp, F.Land, F.Sp, F.Open, F.Sp, F.Forall, F.Sp,
                        F.Open, F.Sp, F.Id("x"), F.Sp, F.Comma, F.Sp, F.Id("y"), F.Sp, F.Colon, F.Sp,
                        F.OpenBrace, F.Sp, F.Id("x"), F.Sp, F.Colon, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Sp, F.Bar, F.Sp,
                        F.Id("NeedsPair"), F.Sp, F.Open, F.Sp, F.Id("D"), F.Sp, F.Comma, F.Sp, F.Id("x"), F.Sp,
                        F.Close, F.Sp, F.CloseBrace, F.Sp, F.Close, F.Sp, F.Comma, F.Sp, F.Id("A"), F.Sp,
                        F.Open, F.Sp, F.Id("x"), F.Sp, F.Close, F.Sp, F.Eq, F.Sp, F.Id("A"), F.Sp,
                        F.Open, F.Sp, F.Id("y"), F.Sp, F.Close, F.Sp, F.Rightarrow, F.Sp, F.Id("x"), F.Sp,
                        F.Eq, F.Sp, F.Id("y"), F.Sp, F.Close))),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("In the wide case the maximum first offset a satisfies d ≤ 2a. The last second-layer offset is a + k with k > 0. Pair coordinates recover the source offset and satisfy the strict inequality needed to place the second coordinate below the last member."))), DescribeRole.Theorem))));
}
