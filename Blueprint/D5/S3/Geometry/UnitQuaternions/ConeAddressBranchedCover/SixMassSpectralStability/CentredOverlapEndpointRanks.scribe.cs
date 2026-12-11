using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability;

internal sealed class CentredOverlapEndpointRanksDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/CentredOverlapEndpointRanks";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Density ranks at the centred overlap endpoints",
        H("Density ranks at the centred overlap endpoints"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("centred-overlap-endpoint-density-ranks"),
                DeclarationHandle.Create(Owner + ".centred_overlap_endpoint_density_ranks"),
                H("Exact ranks of eight-address densities"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a physically attainable set of readings with positive side masses x and y, cross mass z = 2√(xy), and equal-corner shares α, β and γ. At equality (γ − 1/4)² = (α − 1/4)(β − 1/4), the rank is one when min(α, β) = 1/4 or α ≠ β. When α = β > 1/4 and γ = α, the possible ranks are 1, 2, 3 and 4. When α = β > 1/4 and γ = 1/2 − α, the possible ranks are 1 and 2.")),
                    Paragraph(Text("For the rank bounds, the two normalized four-corner frames have a common positive operator with the same rank as the density. Equality in the centred Hilbert–Schmidt bound relates the two families by an affine formula.")),
                    Paragraph(Text("A continuous tensor product of real planar rotations realizes the upper endpoint at each rank. Exchanging the two corner populations gives rank one at the lower endpoint. Opposite signed row pairs give rank two there. The resulting Gram matrices have positive trace and can be normalized while preserving the ranks and the six readings."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("unequal-centred-endpoint-example"),
                DeclarationHandle.Create(Owner + ".unequal_centred_endpoint_example"),
                H("A rank-one state with prescribed unequal corner shares"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Side masses of one quarter and a cross mass of one half admit a state with equal-corner shares one third, seven twelfths and five twelfths. Conditional corner populations of (1/2, 1/6, 1/6, 1/6) and (3/4, 1/12, 1/12, 1/12) give a rank-one witness. Every state with these readings has rank one."))),
                DescribeRole.Theorem))));
}
