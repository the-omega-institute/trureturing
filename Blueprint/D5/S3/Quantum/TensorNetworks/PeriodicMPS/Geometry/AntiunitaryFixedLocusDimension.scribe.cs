using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.PeriodicMPS.Geometry;

internal sealed class AntiunitaryFixedLocusDimensionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/AntiunitaryFixedLocusDimension";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dimension of a parametrized antiunitary fixed locus",
        H("Dimension of a parametrized antiunitary fixed locus"),
        Blocks(
            Describe.Lean(DescribeId.Create("antiunitaryfixedlocusdimension-exists-fixed-chart"),
                DeclarationHandle.Create(Module + ".exists_fixed_chart"),
                H("A local chart for fixed points of an involution"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At a fixed point of a strictly differentiable real involution germ, averaging the involution against its derivative gives a local bi-Lipschitz chart taking fixed points exactly to the fixed subspace of the derivative."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("antiunitaryfixedlocusdimension-dimh-fixed-incidence-le"),
                DeclarationHandle.Create(Module + ".dimH_fixed_incidence_le"),
                H("Dimension of the fixed-point incidence"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite-dimensional family that preserves its real parameter and has complex-antilinear vertical derivative at the fixed points, the Hausdorff dimension of the fixed incidence is at most the sum of the real parameter dimension and the complex fiber dimension."))),
                DescribeRole.Theorem))));
}
