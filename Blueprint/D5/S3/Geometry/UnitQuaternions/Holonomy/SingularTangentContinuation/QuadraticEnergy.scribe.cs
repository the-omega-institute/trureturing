using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation;

internal sealed class SingularTangentQuadraticEnergyDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/QuadraticEnergy.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Extremal symmetric matrix energies.",
        H("Extremal symmetric matrix energies"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("singular-tangent-gram-extremes"),
                DeclarationHandle.Create(Module + "gram_energy_extrema"),
                H("Extrema on the unit sphere"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The extreme eigenvalues of a symmetric matrix are attained as energies of its unit eigenvectors."))),
                DescribeRole.Theorem))));
}
