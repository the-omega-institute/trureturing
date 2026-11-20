using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.PeriodicMPS.Geometry;

internal sealed class AnalyticFoldDimensionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/AnalyticFoldDimension";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The dimension of coincidences between two analytic branches",
        H("The dimension of coincidences between two analytic branches"),
        Blocks(
            Describe.Lean(DescribeId.Create("analyticfolddimension-dimh-image-ambiguous-le"),
                DeclarationHandle.Create(Module + ".dimH_image_ambiguous_le"),
                H("The dimension of coincidences between two analytic branches"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two analytic branches of a strict fold can agree on the residual readout only over the zeros of the analytic difference on the connected positive-level chart. When the difference has a nonzero value, differentiable source parametrizations transfer the resulting codimension bound."))),
                DescribeRole.Theorem))));
}
