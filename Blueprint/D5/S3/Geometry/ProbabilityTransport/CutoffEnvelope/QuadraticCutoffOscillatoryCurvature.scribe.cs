using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope;

internal sealed class QuadraticCutoffOscillatoryCurvatureDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffOscillatoryCurvature";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A cap with stable primitive rates can exhibit oscillations in the normalized curvature.",
        H("Primitive rates and oscillatory curvature at the quadratic removal cutoff"),
        Blocks(Describe.Lean(
            DescribeId.Create("quadratic-cutoff-primitive-rates-allow-oscillatory-curvature"),
            DeclarationHandle.Create(Gid + ".quadratic_cutoff_primitive_rates_allow_oscillatory_curvature"),
            H("A cubic envelope remainder with two curvature subsequential limits"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let d(x) = min(|x+1|, |x|) and f(x) = d(x)(1 + sin(1/d(x))/2), with value zero at d(x) = 0. "
                    + "This continuous nonnegative density gives the cap measure on [−1,1]. Fix r = 0 and budget "
                    + "B = C((0,1]), and let H be the envelope of the readout −x². Write M for the first moment "
                    + "on (0,1] and Q(b) = H(1) + M(b−1) + (B/4)(b²−1).")),
                Paragraph(Text(
                    "The two incoming cap primitives divided by t² tend to 1/2 as t decreases to zero. "
                    + "H equals Q on [1,2), and (H(1−t)−Q(1−t))/t³ tends to 1/24. "
                    + "The ordinary second derivative exists at every sufficiently close slope below one. "
                    + "Along t = 2/(π/2 + 2πn) and t = 2/(3π/2 + 2πn), the normalized curvature "
                    + "(H″(1−t)−B/2)/t tends to 3/8 and 1/8, respectively. It has no limit as t decreases to zero.")),
                Paragraph(Text(
                    "Both inward displacements equal t/2. Translation identifies their mass integrals "
                    + "and makes the transferred first-moment difference equal to the common mass. "
                    + "An antiderivative estimate bounds the oscillatory part of the primitive by a constant times t³. "
                    + "The pointwise curvature reads the cap density at the moving cutoffs and retains its oscillation."))),
            DescribeRole.Theorem))));
}
