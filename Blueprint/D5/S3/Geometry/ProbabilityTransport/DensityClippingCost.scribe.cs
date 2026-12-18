using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class DensityClippingCostDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/DensityClippingCost";
    private const string Digest =
        "Pairwise clipping cost is controlled by the difference of the two densities.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest,
        H("Transport clipping with a common reference measure"),
        Blocks(Describe.Lean(
            DescribeId.Create("density-difference-clipping-bound"),
            DeclarationHandle.Create(Gid + ".coupling_clipping_density_difference"),
            H("An upper bound for the cost lost by clipping"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let P be a real probability measure with finite first absolute moment. "
                    + "Let p and q be measurable nonnegative densities with a common almost-everywhere "
                    + "finite bound and probability laws μ and ν relative to P. Clip both laws by "
                    + "sending x to min(x,R) for a real threshold R. The absolute-distance "
                    + "coupling cost of μ and ν is at most the clipped coupling cost plus the "
                    + "integral of |p−q| times max(x−R,0) against P.")),
                Paragraph(Text(
                    "For a 1-Lipschitz test function, subtract its clipped value before integrating. "
                    + "The two original density terms combine into the single factor p−q. "
                    + "The absolute change in the test function is bounded by the displacement "
                    + "above R. The clipped integrals are controlled by every coupling of the "
                    + "clipped measures. The existing coupling-to-dual estimate gives the result "
                    + "for the original two laws."))),
            DescribeRole.Theorem))));
}
