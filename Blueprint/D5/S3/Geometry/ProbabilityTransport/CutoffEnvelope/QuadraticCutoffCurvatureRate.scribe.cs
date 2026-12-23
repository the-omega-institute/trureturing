using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope;

internal sealed class QuadraticCutoffCurvatureRateDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffCurvatureRate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One-sided power density limits determine the leading excess curvature at the transition.",
        H("One-sided curvature at the quadratic removal cutoff"),
        Blocks(Describe.Lean(
            DescribeId.Create("quadratic-cutoff-boundary-curvature-power"),
            DeclarationHandle.Create(Gid + ".quadratic_cutoff_boundary_curvature_power"),
            H("The curvature correction determined by the cutoff density orders"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let H be the fixed-budget envelope of the readout −x² on [−1,1] for continuous "
                    + "nonnegative cap density f. The upper cutoff r is interior, B is the cap mass "
                    + "of (r,1], and b = 1−r.")),
                Paragraph(Text(
                    "Suppose f(−1+t)/t^(pL−1) and f(r+t)/t^(pR−1) tend to positive numbers cL and cR "
                    + "as t decreases to zero. Continuity forces pL,pR ≥ 1, since for an exponent below one "
                    + "the corresponding ratio is a bounded density multiplied by a positive power of t.")),
                Paragraph(Text(
                    "Let p = max(pL,pR) and let s be the sum of (ci/pi)^(−1/pi) over the sides with pi = p. "
                    + "For sufficiently small positive t, H has an ordinary second derivative at b−t. "
                    + "The quotient (H″(b−t)−B/2)/t^(p−1) tends to (r+1)p s^(−p).")),
                Paragraph(Text(
                    "The two qualifying cutoffs have equal transferred mass m. At a cutoff on side i, "
                    + "the density is asymptotic to pi(ci/pi)^(1/pi)m^(1−1/pi). The interior curvature "
                    + "formula takes the reciprocal of the sum of the two reciprocal densities and multiplies "
                    + "it by the cutoff separation. The separation tends to r+1 and only pi=p contributes "
                    + "to the normalized reciprocal sum. The common-mass rate then gives the stated curvature.")),
                Paragraph(Text(
                    "At r = 0, the density x² gives leading excess curvature t², while the tied-exponent "
                    + "density (1+x)|x| gives leading excess curvature t/4."))),
            DescribeRole.Theorem))));
}
