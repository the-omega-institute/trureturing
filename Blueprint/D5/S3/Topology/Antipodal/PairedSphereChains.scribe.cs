using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Antipodal;

internal sealed class PairedSphereChainsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A continuous even tangent field on the unit three-sphere has a zero.",
        H("Zeros of even tangent fields on the three-sphere"),
        Blocks(Describe.Lean(
            DescribeId.Create("even-tangent-three-sphere-zero"),
            DeclarationHandle.Create("D5/S3/Topology/Antipodal/PairedSphereChains.even_tangent_three_sphere_has_zero"),
            H("An even tangent field has a zero"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Let a continuous map from the unit sphere in real Euclidean four-space take values in that space. " +
                "Suppose it takes equal values at antipodal points and its value at every point is orthogonal to that point. " +
                "Then it vanishes at some point of the sphere."))),
            DescribeRole.Theorem))));
}
