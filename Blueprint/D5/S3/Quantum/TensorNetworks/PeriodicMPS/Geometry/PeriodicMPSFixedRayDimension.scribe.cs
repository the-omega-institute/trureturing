using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.PeriodicMPS.Geometry;

internal sealed class PeriodicMPSFixedRayDimensionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSFixedRayDimension";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A collision dimension criterion for actual periodic MPS",
        H("A collision dimension criterion for actual periodic MPS"),
        Blocks(
            Describe.Lean(DescribeId.Create("periodicmpsfixedraydimension-dimh-reflectionfixedprojectors-le-six"),
                DeclarationHandle.Create(Module + ".dimH_reflectionFixedProjectors_le_six"),
                H("The dimension bound from fixed-point charts"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the fixed-ray incidence is covered by the stated countably many locally Lipschitz images with two real axis parameters and four complex state coordinates, the exceptional fixed-ray set has Hausdorff dimension at most six."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("periodicmpsfixedraydimension-seven-le-dimh-spanningcollisionprojectors-of-chart"),
                DeclarationHandle.Create(Module + ".seven_le_dimH_spanningCollisionProjectors_of_chart"),
                H("A lower bound for actual collision fibers"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In a connected open complex four-dimensional state chart with the stated bi-Lipschitz control, both signs of the marginal chirality determinant, an empty-interior zero set and the six-dimensional exception bound, the actual length-two spanning collision set has Hausdorff dimension at least seven. The reflection produces the distinct competitor with the same normalized adjacent marginal."))),
                DescribeRole.Theorem))));
}
