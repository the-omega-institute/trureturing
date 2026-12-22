using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope;

internal sealed class QuadraticCutoffComplementaryCurvatureDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffComplementaryCurvature";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Complementary oscillations in two incoming density profiles can give a convergent curvature rate.",
        H("Complementary density oscillations at the quadratic removal cutoff"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("complementary-cutoff-density"),
                DeclarationHandle.Create(Gid + ".complementaryCutoffDensity"),
                H("Density from two inverse cutoff charts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Write p(s) = s/2 − s² sin(1/s)/16 and q(s) = s/2 + s² sin(1/s)/16 on [0,1/4], "
                    + "with value zero at the origin. For each chart Δ = p or q, its profile is "
                    + "g(Δ(s)) = (s/4)/Δ′(s) for 0 < s ≤ 1/4 and g(0) = 0. "
                    + "Use the p profile at distance x+1 to the right of −1 and the q profile at x to the right of zero. "
                    + "Interpolate linearly from the end of the left profile to zero at x = 0. "
                    + "Extend the density by zero to the left of −1 and by the upper endpoint value to the right "
                    + "of the q profile."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("quadratic-cutoff-complementary-densities-allow-stable-curvature"),
                DeclarationHandle.Create(Gid + ".quadratic_cutoff_complementary_densities_allow_stable_curvature"),
                H("Oscillating pointwise densities with a curvature limit of one quarter"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The cap density f is continuous and nonnegative. Let C have density f with respect "
                        + "to Lebesgue measure restricted to [−1,1]. Write B = C((0,1]) and M for the "
                        + "first moment on (0,1]. Let H be the envelope for −x² "
                        + "on [−1,1] with budget B and set Q(b) = H(1) + M(b−1) + (B/4)(b²−1). "
                        + "Both incoming primitives divided by distance squared tend to 1/2 as distance decreases to zero.")),
                    Paragraph(Text(
                        "For 0 < s < 1/4, the left cutoff is L = −1+p(s) and the right cutoff is R = q(s). "
                        + "Both displacements are positive, with p(s)+q(s) = s and L+R = −(1−s). Each moving interval gains or loses exactly "
                        + "s²/8, so [−1,L) and (R,1] together carry budget B. The ordinary second derivative "
                        + "exists there and satisfies H″(1−s) = B/2 + s(1/4 + s² sin(1/s)/32). "
                        + "Thus the normalized excess over B/2 tends to 1/4. "
                        + "H equals Q on [1,2), and (H(1−s)−Q(1−s))/s³ tends to 1/24.")),
                    Paragraph(Text(
                        "At s = 1/(2π(n+1)) the normalized pair (f(L)/p(s), f(R)/q(s)) tends to (8/9,8/7). "
                        + "At s = 1/(π+2π(n+1)) it tends to (8/7,8/9). "
                        + "Neither density ratio has a limit as its distance decreases to zero.")),
                    Paragraph(Text(
                        "The inverse charts prescribe the same mass s²/8, so the two reciprocal densities sum to 4/s "
                        + "by p′(s)+q′(s) = 1. The curvature reads this sum and the gap R−L. "
                        + "The derivative of H(1−s)−Q(1−s) with respect to s is the upper transferred first "
                        + "moment minus the lower one. Their difference divided by the transferred mass tends "
                        + "to one because the two intervals shrink to zero and −1. The common value at s = 0 "
                        + "and the slope rate give the cubic coefficient."))),
                DescribeRole.Theorem))));
}
