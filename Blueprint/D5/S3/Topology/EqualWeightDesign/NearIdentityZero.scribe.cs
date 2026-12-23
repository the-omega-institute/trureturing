using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.EqualWeightDesign;

internal sealed class EqualWeightDesignNearIdentityZeroDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Topology/EqualWeightDesign/NearIdentityZero.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict boundary closeness to the identity forces a zero.",
        H("Equal Weight Design Near Identity Zero"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("equalweightdesignnearidentityzero-exists-zero-of-boundary-close"),
                DeclarationHandle.Create(Prefix + "exists_zero_of_boundary_close"),
                H("exists_zero_of_boundary_close"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let r > 0 and let f map the closed ball of radius r centered at zero continuously into its ambient finite-dimensional real inner product space. If ‖f(x) − x‖ < r at every point with ‖x‖ = r, then f vanishes at a point of the ball."))),
                DescribeRole.Theorem))));
}
