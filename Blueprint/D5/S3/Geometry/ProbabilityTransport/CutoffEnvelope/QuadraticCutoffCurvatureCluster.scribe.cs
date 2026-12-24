using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope;

internal sealed class QuadraticCutoffCurvatureClusterDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffCurvatureCluster";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The bounded cluster sets of the normalized ordinary cutoff curvature are classified at fixed primitive and cubic rates.",
        H("Bounded curvature cluster intervals at the quadratic removal cutoff"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("quadratic-cutoff-curvature-cluster-classification"),
                DeclarationHandle.Create(Gid + ".quadratic_cutoff_curvature_cluster_classification"),
                H("Every bounded nonnegative closed interval containing one quarter occurs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let C have a continuous nonnegative density f against Lebesgue measure on [−1,1]. "
                        + "Fix the budget B = C((0,1]) and let H be the envelope for −x² on [−1,1]. "
                        + "Write M for the first moment on (0,1] and Q(b) = H(1) + M(b−1) + (B/4)(b²−1). "
                        + "Suppose both incoming densities are positive on punctured intervals next to −1 and zero. "
                        + "Assume that the two incoming primitives divided by distance squared tend to 1/2 "
                        + "and that (H(1−s)−Q(1−s))/s³ tends to 1/24 as s decreases to zero. "
                        + "If K(s) = (H″(1−s)−B/2)/s is bounded on a positive neighborhood of zero, "
                        + "its set of cluster values is [l,u] for some finite l,u with 0 ≤ l ≤ 1/4 ≤ u.")),
                    Paragraph(Text(
                        "At every sufficiently small positive s, the intermediate value theorem matches the gain "
                        + "from (−1,−1+p) to the loss from (0,s−p). Both displacements are strictly positive. "
                        + "The matched cutoffs give an ordinary second derivative and a continuous nonnegative K. "
                        + "The clipped-tail derivative at s = 0 gives zero value and slope for E(s) = H(1−s)−Q(1−s), "
                        + "and its derivative is continuous at zero. Since E″(s) = sK(s), two Cauchy mean value "
                        + "applications give E(s)/s³ = K(r)/6 for some 0 < r < s. The cubic limit places one quarter "
                        + "between the limits inferior and superior. Connected images of positive intervals and "
                        + "boundedness identify the full interval between those limits with the cluster set.")),
                    Paragraph(Text(
                        "Conversely, prescribe an interval [l,u] with 0 ≤ l ≤ 1/4 ≤ u. "
                        + "For n = 0,1,2,… use disjoint triangular pulses centered at aₙ = 2⁻ⁿ⁻³ with half-width aₙ². "
                        + "Their host profile k(t) equals one quarter between pulses and is linear on either side "
                        + "of each center. Even n have center value u. Odd n have center values "
                        + "l + (1/4−l)/(n+2), which approach l and remain positive even when l = 0. "
                        + "For g(t) = 4tk(t) and g(0) = 0, each pulse changes the primitive by O(aₙ³). "
                        + "Summing the geometric tail gives integral from 0 to t of g equal to t²/2 + O(t³).")),
                    Paragraph(Text(
                        "Set f(x) = g(min(|x+1|,|x|)), so f(−1+t) = f(t) throughout 0 < t < 1/2. "
                        + "At 0 < s < 1, the cutoffs −1+s/2 and s/2 share the "
                        + "prescribed budget because both transferred intervals have the same mass. Their "
                        + "separation is one. At slope 1−s, both ordinary derivatives exist and the curvature law gives K(s) = k(s/2). "
                        + "The upper transferred "
                        + "first moment minus the lower one equals the transferred mass, by translation by one. "
                        + "This gives E′(s) = s²/8 + O(s³) and the cubic coefficient 1/24. On the clipped side H agrees with Q on [1,2). "
                        + "The construction includes the singleton {1/4} and every allowed interval with lower endpoint zero."))),
                DescribeRole.Theorem))));
}
