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
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Convexity/peyrecuturi2019computational")),
            Blocks(
                Paragraph(Text(
                    "Let P be a real probability measure with finite first absolute moment. "
                    + "Let p and q be measurable nonnegative densities with a common almost-everywhere "
                    + "finite bound and probability laws μ and ν relative to P. Clip both laws by "
                    + "sending x to min(x,R) for a real threshold R. The absolute-distance "
                    + "coupling cost of μ and ν is at most the clipped coupling cost plus the "
                    + "integral of |p−q| times max(x−R,0) against P.")),
                Paragraph(Text(
                    "Write T(x) = min(x,R) and let Δf be the difference of the two expectations "
                    + "of a 1-Lipschitz function f. The original Δf minus the clipped Δf equals "
                    + "the integral of (p−q)(f−f∘T) against P. The inequalities "
                    + "|f(x)| ≤ |x| + |f(0)| and |f(T(x))| ≤ |x| + |R| + |f(0)| "
                    + "give integrability using the density bound and the finite first moment. "
                    + "Since |f(x)−f(T(x))| ≤ max(x−R,0), the signed integral is bounded by "
                    + "the stated penalty. Every coupling bounds the clipped Δf. The repository's "
                    + "coupling-to-dual estimate bounds the original cost by the supremum of Δf.")),
                Paragraph(Text(
                    "At R = 0, use the equal mixture of point masses at 0 and 1 for P and "
                    + "take the two laws to be the individual point masses. The original cost "
                    + "and the penalty both equal one, and the clipped cost is zero. Thus one "
                    + "is the smallest universal coefficient of the penalty.")),
                Paragraph(Text(
                    "Proposition 2.5 in the cited source gives the Kantorovich dual. "
                    + "Equation (6.1) gives the 1-Lipschitz test formulation for the "
                    + "absolute-distance cost."))),
            DescribeRole.Theorem))));
}
