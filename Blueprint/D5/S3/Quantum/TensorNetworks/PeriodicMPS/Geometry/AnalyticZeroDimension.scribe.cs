using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.PeriodicMPS.Geometry;

internal sealed class AnalyticZeroDimensionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/AnalyticZeroDimension";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dimension of the zero set of a nonzero analytic function",
        H("Dimension of the zero set of a nonzero analytic function"),
        Blocks(
            Describe.Lean(DescribeId.Create("analyticzerodimension-dimh-zero-le"),
                DeclarationHandle.Create(Module + ".dimH_zero_le"),
                H("Dimension of the zero set of a nonzero analytic function"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A nonzero real-analytic scalar on a connected open subset of a finite-dimensional real normed space has zero set of Hausdorff dimension at most one less than the ambient dimension. The proof covers the zeros by distinguished regular derivatives and countably many implicit charts."))),
                DescribeRole.Theorem))));
}
