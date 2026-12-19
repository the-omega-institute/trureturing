using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.ZeroCyclicEqualization;

internal sealed class KawabeStrongOffsetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An extremal height with no common one yields the first upper product for the literal minimum cost.",
        H("Strong offset with positive gap overlap"),
        Blocks(
            Describe.Lean(DescribeId.Create("kawabe-strong-offset-law"),
                DeclarationHandle.Create("D5/S1/Words/ZeroCyclicEqualization/KawabeStrongOffset.zeroCyclicCost_le_no_common_at_extremum"),
                H("Strong offset with positive gap overlap"),
                StatementSource.FromAuthor(Disp(Seq(new Formula.Apply(F.Id("zeroCyclicCost"), [F.Id("u"), F.Id("v")]), Sp, Leq, Sp, Seq(Seq(Open, Seq(Seq(F.Id("n"), Sp, Minus, Sp, F.Id("w")), Sp, Minus, Sp, D(1)), Close), Sp, Cdot, Sp, Seq(Open, Seq(F.Id("w"), Sp, Minus, Sp, D(1)), Close))))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/WordFactorizations/kawabe2026zerocyclicequalization")),
                Blocks(Paragraph(Text("Let n and w be positive and u and v have length n and weight w. Assume either every minimum-height position has at least one zero bit or every maximum-height position has at least one zero bit. Height uses the inclusive prefix-count difference. The right side uses natural subtraction and is included in WithTop of the naturals. A strongly connected offset with positive overlap reduces the total positive demand and gives this bound."))),
                DescribeRole.Theorem))));
}
