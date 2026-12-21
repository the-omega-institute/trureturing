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
                Blocks(Paragraph(Text("At positive threshold, the correction moves the eligible leaf run, rotates the unary mask and exchanges the initial root-width cases on the specified threshold source. The corrected D count equals the original C count at the same threshold. The inverse recovers the initial root width and the moved leaf run. At threshold zero the correction is the identity, and the count identity holds for nonempty legal words."))),
                DescribeRole.Theorem)),
        []));
}
