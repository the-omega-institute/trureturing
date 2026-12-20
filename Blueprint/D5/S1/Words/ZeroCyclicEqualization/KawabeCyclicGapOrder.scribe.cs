using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.ZeroCyclicEqualization;

internal sealed class KawabeCyclicGapOrderDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Distinct selected zero gaps bound the change of prefix-count difference at common ones.",
        H("Cyclic gap selections and common-one heights"),
        Blocks(
            Describe.Lean(DescribeId.Create("kawabe-cyclic-gap-order-law"),
                DeclarationHandle.Create("D5/S1/Words/ZeroCyclicEqualization/KawabeCyclicGapOrder.commonOne_height_bound"),
                H("Cyclic gap selections and common-one heights"),
                StatementSource.FromAuthor(Disp(Seq(Seq(Lvert, Sp, Seq(new Formula.Apply(F.Id("height"), [F.Id("u"), F.Id("v"), F.Id("b")]), Sp, Minus, Sp, new Formula.Apply(F.Id("height"), [F.Id("u"), F.Id("v"), F.Id("a")])), Sp, Rvert), Sp, Leq, Sp, Seq(F.Id("w"), Sp, Minus, Sp, Seq(Lvert, Sp, F.Id("T"), Sp, Rvert))))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/WordFactorizations/kawabe2026zerocyclicequalization")),
                Blocks(Paragraph(Text("Let u and v be binary words on Fin n, each with positive weight w. The selected positions T have injective gap indices in both words. At a and b both bits are one. Height is the inclusive prefix-count difference. The right side is natural subtraction followed by the integer cast. This estimates the variation at common ones directly from the number of unused gaps."))),
                DescribeRole.Theorem))));
}
