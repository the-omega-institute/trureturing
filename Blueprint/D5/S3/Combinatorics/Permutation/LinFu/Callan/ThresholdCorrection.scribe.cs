using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Callan;

internal sealed class LinFuCallanThresholdCorrectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A threshold correction and its inverse transport weighted slot statistics.",
        H("The weighted threshold identity"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-callan-threshold-correction"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Callan/ThresholdCorrection.correction_stat"),
                H("The weighted threshold identity"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Move the eligible leaf run, rotate the unary mask and exchange the initial root-width cases. The corrected word has the D statistic of the original C statistic at the same threshold. The inverse recovers the initial root width and the moved leaf run."))),
                DescribeRole.Theorem)),
        []));
}
