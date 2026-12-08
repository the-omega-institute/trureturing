using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups.Marashdeh;

internal sealed class ResultDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/NumericalSemigroups/Marashdeh/Result";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Marashdeh's type inequality for conductor at most three times the multiplicity.", "evidence-not-specified-by-formal-manifest"),
        H("Marashdeh’s type inequality for conductor at most three times the multiplicity"),
        Blocks(
            Paragraph(Text("Let S be a proper numerical semigroup, let m be its least positive member, let F be its greatest gap, and put c = F + 1. The theorem counts the pseudo-Frobenius numbers and minimal generators. Its sum counts the members of S in the strict-left interval (f,F] for each pseudo-Frobenius number f.")),
            Describe.Lean(DescribeId.Create("conjecture49-of-conductor-le-three-mul"),
                DeclarationHandle.Create(Module + ".conjecture49_of_conductor_le_three_mul"), H("Marashdeh’s type inequality for conductor at most three times the multiplicity"),
                StatementSource.FromAuthor(F.Disp(F.Seq(F.Forall, F.Sp, F.Seq(F.Open, F.Id("S"), F.Colon, new Formula.FunctionCall(FormulaIdentifier.Create("AddSubmonoid"), [F.Seq(F.Mathbb, F.Grp(F.Id("N")))]), F.Close), F.Sp, F.Seq(F.Open, F.Id("P"), F.Colon, new Formula.FunctionCall(FormulaIdentifier.Create("Parameters"), [F.Id("S")]), F.Close), F.Sp, F.Comma, F.Sp, F.Seq(F.Seq(F.Seq(F.Id("P"), F.Dot, F.Id("conductor")), F.Sp, F.Le, F.Sp, F.Seq(F.D(3), F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("m")))), F.Sp, F.Rightarrow, F.Sp, F.Seq(new Formula.FunctionCall(FormulaIdentifier.Create("card"), [F.Seq(F.Id("P"), F.Dot, F.Id("pf"))]), F.Sp, F.Le, F.Sp, F.Seq(F.Seq(new Formula.FunctionCall(FormulaIdentifier.Create("card"), [F.Seq(F.Id("P"), F.Dot, F.Id("primitives"))]), F.Sp, F.Minus, F.Sp, F.D(1)), F.Sp, F.Plus, F.Sp, F.Seq(F.Sum, F.Underscore, F.Grp(F.Seq(F.Id("f"), F.Sp, F.InMacro, F.Sp, F.Seq(F.Id("P"), F.Dot, F.Id("pf")))), F.Sp, new Formula.FunctionCall(FormulaIdentifier.Create("card"), [new Formula.FunctionCall(FormulaIdentifier.Create("filterIn"), [F.Id("S"), new Formula.FunctionCall(FormulaIdentifier.Create("Ioc"), [F.Id("f"), F.Seq(F.Id("P"), F.Dot, F.Id("F"))])])])))))))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/marashdeh2026typebound")), Blocks(Paragraph(Text("The positive-offset case assigns each mixed lift to a first-layer primitive, a pair with second coordinate 2m, a second-layer primitive, or a pair of second-layer offsets. For ordinary pairs the difference recovers the source offset. When the ordinary pair would reach L, an intermediate member gives a replacement pair and the first-layer membership test excludes collisions. The wide pair assignment and the separate width-zero route complete the low charge."))), DescribeRole.Theorem))));
}
