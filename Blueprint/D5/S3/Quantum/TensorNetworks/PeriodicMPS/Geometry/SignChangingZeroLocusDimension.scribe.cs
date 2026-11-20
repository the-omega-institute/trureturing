using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.PeriodicMPS.Geometry;

internal sealed class SignChangingZeroLocusDimensionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/SignChangingZeroLocusDimension";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Hausdorff dimension of a sign-changing zero set",
        H("Hausdorff dimension of a sign-changing zero set"),
        Blocks(
            Describe.Lean(DescribeId.Create("signchangingzerolocusdimension-le-dimh-zero"),
                DeclarationHandle.Create(Module + ".le_dimH_zero"),
                H("A zero set that separates the signs"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On a preconnected open subset of a finite-dimensional real normed space, a continuous function with both signs and a zero set of empty interior has zero set of Hausdorff dimension at least one less than the real dimension. Translated segments allow a Lipschitz projection of local zeros onto an open part of a complementary hyperplane."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("signchangingzerolocusdimension-le-dimh-zero-diff"),
                DeclarationHandle.Create(Module + ".le_dimH_zero_diff"),
                H("Removing a lower-dimensional exception"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The same lower bound survives removal of an exceptional set of strictly smaller Hausdorff dimension."))),
                DescribeRole.Theorem))));
}
