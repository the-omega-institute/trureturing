using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Callan;

internal sealed class LinFuCallanProductThresholdDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Thresholds in a grafted tree reduce to ranks in its two label sets.",
        H("Tree product with rank thresholds"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-callan-product-threshold"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Callan/ProductThreshold.rankedProductEquiv"),
                H("Tree product with rank thresholds"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two sorted factor alphabets translate global leaf inequalities into bounds on local first leaves. Apply the label-rank equivalences and graft the relabelled factors to recover the constrained tree."))),
                DescribeRole.Definition)),
        []));
}
