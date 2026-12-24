using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class GlobalSurvivalQuantizationDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/GlobalSurvivalQuantization";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A coupling controls the change in the best uniform survival correction.",
        H("Stability of survival correction under quantization"),
        Blocks(
            Describe.Lean(DescribeId.Create("uniform-survival-transport"),
                DeclarationHandle.Create(Gid + ".exists_uniform_survival_transport"),
                H("Transport of a signed correction at every threshold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let π couple two finite real measures μ and ν carried by [a,∞), where a > 0. "
                        + "For an almost-everywhere measurable source profile h with |h| ≤ Δ μ-almost everywhere, there "
                        + "exists a measurable target profile with the same cap and signed integral. "
                        + "Its positive and negative part integrals are each bounded by the corresponding "
                        + "source part integral.")),
                    Paragraph(Text(
                        "The transfer controls the survival contribution, defined by integrating "
                        + "the profile against K(t,w) = max(1−t/w,0). At every nonnegative threshold "
                        + "the absolute difference is at most Δ times the π-integral of "
                        + "|w−v|/max(w,v). The same target profile works for all thresholds.")),
                    Paragraph(Text(
                        "For two positive times, the largest difference between their kernel values "
                        + "occurs at the smaller time. The bound survives clipping and remains at most "
                        + "one even for distant pairs. Applying the signed transport estimate to these "
                        + "tests gives the simultaneous bound."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("infimal-error-stability"),
                DeclarationHandle.Create(Gid + ".infimal_error_stability"),
                H("Stability of the infimal uniform correction error"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use the same coupling and support assumptions. Fix a cap, a net mass, and "
                        + "two upper bounds on the part integrals. Assume an almost-everywhere measurable feasible "
                        + "profile exists on μ. For each feasible profile take the supremum over "
                        + "nonnegative thresholds of the absolute sum of its survival contribution "
                        + "and a common bounded residual. The infima of these suprema for μ and ν "
                        + "differ by at most Δ times the coupling integral of |w−v|/max(w,v).")),
                    Paragraph(Text(
                        "The transported profile preserves feasibility and changes the supremum by "
                        + "at most the coupling bound. Interchanging the coordinates of the coupling "
                        + "gives the reverse comparison. Taking infima in both inequalities uses "
                        + "nonempty feasible families and bounded objectives.")),
                    Paragraph(Text(
                        "A finite-range measurable map gives a coupling to a finite atomic measure "
                        + "through its graph. An upper and a lower bound on the atomic optimum then "
                        + "bound the original optimum after allowing the coupling error on both sides. "
                        + "The residual must be common to both optimization problems."))),
                DescribeRole.Theorem))));
}
