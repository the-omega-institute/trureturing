using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class CauchyCellLocalizedTraceDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/CauchyCellLocalizedTrace";

    private static readonly LibraryNoteRef BookProof =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026cauchycellstrictdecrease");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Measurable localizations of the Cauchy trace",
        H("Measurable localizations of the Cauchy trace"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-localize-cell-ae"),
                DeclarationHandle.Create(Owner + ".localizeCell_ae"),
                H("Cell localization is multiplication by an indicator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("The bounded localization operator keeps a representative on the " +
                        "measurable test set and gives zero elsewhere."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-localized-trace-equal-cell-oscillation"),
                DeclarationHandle.Create(Owner + ".localized_trace_equalCellOscillation"),
                H("The localized trace reads the mass imbalance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("The expectation of a localization in each unit wave is the measure of " +
                        "that set in the cell. Multiplying by the alias-mass imbalance gives the " +
                        "signed trace, which vanishes at equal mass."))),
                DescribeRole.Theorem))));
}
