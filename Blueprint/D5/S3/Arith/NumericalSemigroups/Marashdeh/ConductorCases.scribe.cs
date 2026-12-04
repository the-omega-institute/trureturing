using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups.Marashdeh;

internal sealed class ConductorCasesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/NumericalSemigroups/Marashdeh/ConductorCases";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "The fixed-shift and residue counts treat the low conductor and zero offset.", "evidence-not-specified-by-formal-manifest"),
        H("The low conductor and zero offset cases"),
        Blocks(
            Paragraph(Text("For c ≤ 2m, shift a decomposable terminal lift by the largest positive nonmaximal Apéry element. Recover the lift from the primitive or from the first coordinate of its incidence. For 2m < c ≤ 3m and L = 2m, every positive Apéry element is at least m + d for d = c − 2m. The decomposable ones occupy an interval of size m − d, leaving at least d − 1 positive primitives.")),
            Describe.Lean(DescribeId.Create("conjecture49-of-conductor-le-two-mul"),
                DeclarationHandle.Create(Module + ".conjecture49_of_conductor_le_two_mul"), H("conjecture49 of conductor le two mul"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                        F.Forall, F.Sp, F.Open, F.Sp, F.Id("S"), F.Sp, F.Colon, F.Sp, F.Id("AddSubmonoid"), F.Sp,
                        F.Open, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Sp, F.Close, F.Sp, F.Close, F.Sp, F.Open, F.Sp,
                        F.Id("P"), F.Sp, F.Colon, F.Sp, F.Id("Parameters"), F.Sp, F.Open, F.Sp, F.Id("S"), F.Sp,
                        F.Close, F.Sp, F.Close, F.Sp, F.Comma, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("conductor")), F.Sp, F.Le, F.Sp,
                        F.D(2), F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("m")), F.Sp, F.Rightarrow, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("type")), F.Sp, F.Le, F.Sp,
                        F.Seq(F.Id("P"), F.Dot, F.Id("edim")), F.Sp, F.Minus, F.Sp, F.D(1), F.Sp, F.Plus, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("sigma"))))),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("conjecture49-of-two-mul-lt-conductor-of-last-eq-two-mul"),
                DeclarationHandle.Create(Module + ".conjecture49_of_two_mul_lt_conductor_of_last_eq_two_mul"), H("conjecture49 of two mul lt conductor of last eq two mul"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                        F.Forall, F.Sp, F.Open, F.Sp, F.Id("S"), F.Sp, F.Colon, F.Sp, F.Id("AddSubmonoid"), F.Sp,
                        F.Open, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Sp, F.Close, F.Sp, F.Close, F.Sp, F.Open, F.Sp,
                        F.Id("P"), F.Sp, F.Colon, F.Sp, F.Id("Parameters"), F.Sp, F.Open, F.Sp, F.Id("S"), F.Sp,
                        F.Close, F.Sp, F.Close, F.Sp, F.Comma, F.Sp, F.Open, F.Sp, F.D(2), F.Sp,
                        F.Seq(F.Id("P"), F.Dot, F.Id("m")), F.Sp, F.Lt, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("conductor")), F.Sp, F.Land, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("conductor")), F.Sp,
                        F.Le, F.Sp, F.D(3), F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("m")), F.Sp, F.Land, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("last")), F.Sp,
                        F.Eq, F.Sp, F.D(2), F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("m")), F.Sp, F.Close, F.Sp, F.Rightarrow, F.Sp,
                        F.Seq(F.Id("P"), F.Dot, F.Id("type")), F.Sp, F.Le, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("edim")), F.Sp, F.Minus, F.Sp, F.D(1), F.Sp,
                        F.Plus, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("sigma"))))),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets."))), DescribeRole.Theorem))));
}
