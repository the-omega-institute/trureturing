using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class GeometricSurvivalQuantizationDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/GeometricSurvivalQuantization";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Geometric cells give a sharp cutoff radius for relative displacement and an explicit error bound for finite atomic survival correction.",
        H("Geometric quantization of survival correction"),
        Blocks(
            Describe.Lean(DescribeId.Create("geometric-radius-lower-bound"),
                DeclarationHandle.Create(Gid + ".geometric_radius_lower_bound"),
                H("Sharp lower bound for the uniform radius"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a positive lower endpoint a and a ratio q > 1, consider any N positive sites. "
                    + "There is a time in [a, aq^(2N)] whose relative distance |w−v|/max(w,v) from "
                    + "every site v is at least 1−1/q. A site strictly closer than 1−1/q cannot cover "
                    + "two of the N+1 endpoints a q^(2i). The pigeonhole principle applies even when "
                    + "some sites lie outside the cutoff."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("geometric-quantization-stability"),
                DeclarationHandle.Create(Gid + ".geometric_quantization_stability"),
                H("Finite atomic comparison with a cutoff and tail"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "With N ≥ 1, choose sites at a q^(2i+1) for 0 ≤ i < N. Assign each time "
                        + "in the cutoff B = a q^(2N) to its geometric cell's midpoint on the "
                        + "logarithmic scale. Extend the first and last cells outside the cutoff. "
                        + "This measurable map Q has relative distortion at most 1−1/q on [a,B]. "
                        + "The pushforward is the sum of the site masses times the corresponding Dirac measures.")),
                    Paragraph(Text(
                        "For a finite reference measure μ carried by [a,∞), the pushforward by (id,Q) "
                        + "couples μ to its atomic approximation. On the cutoff the relative cost is "
                        + "at most 1−1/q, and on (B,∞) it is at most one. If the source problem is feasible "
                        + "and the common residual is bounded on nonnegative thresholds, the two infimal "
                        + "errors differ by at most Δ times [(1−1/q) μ([a,B]) + μ((B,∞))]. "
                        + "The cap, signed mass and two part budgets are the same in the two problems."))),
                DescribeRole.Theorem))));
}
