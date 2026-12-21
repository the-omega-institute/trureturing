using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointCappedSlopeDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointCappedSlope";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Pairwise crossings suffice for the attained capped two-moment certificate.",
        H("Finite slopes for capped two-moment loss"),
        Blocks(Describe.Lean(
            DescribeId.Create("exists-primal-finite-slope-cutoff"),
            DeclarationHandle.Create(Gid + ".exists_primal_finite_slope_cutoff"),
            H("Attainment at a residual crossing or zero"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Fix nonempty finite labelled real times and readouts, with nonnegative baseline "
                    + "masses and a nonnegative absolute-cost budget. The maximum over capped mass "
                    + "changes with both moments zero equals the minimum canonical cutoff cost at zero "
                    + "slope and at all crossings of two residual lines with distinct times. At each "
                    + "of these slopes, use the deficits of the individual labels as the cutoff candidates.")),
                Paragraph(Text(
                    "At a minimizing slope, choose the largest observed deficit at or below an optimal "
                    + "cutoff. This preserves its weight inequalities. Compare the nearest candidate "
                    + "slope with its reflection about the minimizing slope. Neither comparison reverses a "
                    + "residual order, and the same cutoff label then gives an affine midpoint identity. "
                    + "Both endpoint costs bound the primal maximum from above, so both attain it.")),
                Paragraph(Text(
                    "The closed comparisons allow new ties at a crossing. A pair with equal times "
                    + "has a constant residual difference. If all times coincide, zero slope alone suffices."))),
            DescribeRole.Theorem))));
}
