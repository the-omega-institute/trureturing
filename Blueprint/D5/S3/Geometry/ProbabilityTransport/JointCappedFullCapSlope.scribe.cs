using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointCappedFullCapSlopeDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointCappedFullCapSlope";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The full two-atom cap fixes the mean at which a minimizing affine slope supports the readout.",
        H("Optimal affine slopes at a full two-atom cap"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("full-cap-fixed-slope-max"),
                DeclarationHandle.Create(Gid + ".full_cap_fixed_slope_max"),
                H("Attainment at a fixed slope"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On the unit interval with continuous readout and positive endpoint capacities, "
                    + "assume the common mass limit covers the sum of the capacities. At any fixed "
                    + "slope, the payoff attains its maximum. The full cap is the removal and the "
                    + "addition is concentrated at a maximizer of the corrected readout."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("full-cap-minimizer-iff"),
                DeclarationHandle.Create(Gid + ".full_cap_minimizer_iff"),
                H("Supporting slopes characterize all minimizers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For continuous concave readout under the full-cap budget, the equal-moment "
                    + "maximum is attained by removing the cap and adding at its mean. An affine "
                    + "slope minimizes the fixed-slope maximum exactly when its corrected readout "
                    + "attains its maximum at the same mean."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sqrt-full-cap-optimum"),
                DeclarationHandle.Create(Gid + ".sqrt_full_cap_optimum"),
                H("Exact square-root optimum and minimizing slope"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For the square-root readout and positive left and right capacities A and E, "
                    + "assume the budget can use both capacities. The unique minimizing slope is "
                    + "half the square root of the ratio of total capacity to right capacity. "
                    + "The value is the square root of the product of right and total capacity, "
                    + "less the right capacity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sqrt-full-cap-attaining-pair"),
                DeclarationHandle.Create(Gid + ".sqrt_full_cap_attaining_pair"),
                H("A square-root attaining pair"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Under the same full-cap conditions, remove the entire cap and add the same "
                    + "mass at the ratio of right to total capacity. The pair has equal moments "
                    + "and attains both the constrained value and the corrected payoff at the "
                    + "unique minimizing slope."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sqrt-full-cap-attained-limits"),
                DeclarationHandle.Create(Gid + ".sqrt_full_cap_attained_limits"),
                H("Normalized limits as the right capacity vanishes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix a positive left capacity. As right capacity decreases to zero, assume "
                    + "the common budget eventually covers the full cap and the chosen slopes "
                    + "eventually minimize the objective. The slope multiplied by the square root "
                    + "of right capacity tends to half the square root of left capacity. The "
                    + "attained value divided by the square root of right capacity tends to the "
                    + "square root of left capacity."))),
                DescribeRole.Theorem))));
}
