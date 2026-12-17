using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class CauchyCellWidthModulusDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/CauchyCellWidthModulus";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026cauchycellstrictdecrease");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quantitative width variation on compact intervals", H("Quantitative width variation on compact intervals"), Blocks(
            Describe.Lean(DescribeId.Create("cauchy-width-quantitative-modulus"),
                DeclarationHandle.Create(Owner + ".profile_quantitative"), H("Positive secant and derivative bounds"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("For positive a<B, the continuous phase gap has a positive minimum m on [a,B]². Both the secant lower bound and the almost-everywhere lower bound on the negative derivative use m/B. Their upper constant is 4 exp(-1)/a. The width profile is absolutely continuous on the interval. [Reviewed argument](https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412)."))),
                DescribeRole.Theorem))));
}
