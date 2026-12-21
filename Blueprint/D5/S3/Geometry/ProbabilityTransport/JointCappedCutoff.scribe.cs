using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointCappedCutoffDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointCappedCutoff";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A weighted cutoff gives the attained affine certificate at each fixed slope for capped two-moment loss.",
        H("Weighted cutoffs for capped two-moment loss"),
        Blocks(Describe.Lean(
            DescribeId.Create("exists-primal-cutoff-dual"),
            DeclarationHandle.Create(Gid + ".exists_primal_cutoff_dual"),
            H("Fixed-slope cutoff and attained global minimum"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Take a nonempty finite family of labelled real times with real readouts, "
                    + "nonnegative baseline masses, and a nonnegative absolute-cost budget. "
                    + "At a fixed slope, subtract the slope times time from each readout. "
                    + "Each deficit is its difference below the largest resulting readout.")),
                Paragraph(Text(
                    "For a nonnegative cutoff, the canonical intercept is the largest "
                    + "adjusted readout minus half the cutoff, and the budget multiplier "
                    + "is half the cutoff. The cost is half the budget times the cutoff "
                    + "plus the sum of the baseline masses times the positive excesses "
                    + "of the deficits above that cutoff. The canonical certificate attains "
                    + "the fixed-slope minimum precisely when the weight of the deficits "
                    + "strictly above the cutoff is at most half the budget, and either "
                    + "the cutoff is zero or the weight at or above it is at least half "
                    + "the budget.")),
                Paragraph(Text(
                    "Such a cutoff exists for every slope. Minimizing its cost over "
                    + "slopes attains the maximum of the original pairing, with both "
                    + "moments conserved, all updated masses nonnegative, and the "
                    + "absolute cost within budget."))),
            DescribeRole.Theorem))));
}
