using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class ReciprocalMomentRobustnessDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/ReciprocalMomentRobustness";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Errors that conserve the reciprocal moment have a sharp bound from the essential oscillation.",
        H("Residual robustness under reciprocal-moment conservation"),
        Blocks(Describe.Lean(
            DescribeId.Create("stable-iff-balanced-gap"),
            DeclarationHandle.Create(Gid + ".stable_iff_balanced_gap"),
            H("An exact comparison for conserving errors"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "The finite carrier lies on a positive ray with lower bound at most the left cut. "
                    + "The starting density is integrable, and the proposed threshold q belongs to the "
                    + "closed band. Each signed integrable error has zero integral after division by "
                    + "time, and the integral of its reciprocal-weighted absolute value is at most "
                    + "the nonnegative budget.")),
                Paragraph(Text(
                    "The proposed threshold survives every such error exactly when its residual gap "
                    + "to each competitor covers half the budget times the difference between the "
                    + "essential supremum and infimum of the signed hinge difference. The zero "
                    + "carrier contributes zero.")),
                Paragraph(Text(
                    "The pairing is invariant under a constant shift of the hinge difference. "
                    + "Centering at the midpoint of the essential bounds gives the upper bound. "
                    + "For the converse, normalize nonnegative densities on sets near the two "
                    + "essential bounds, each with half the reciprocal budget, and subtract the "
                    + "low-level density from the high-level density. The reciprocal integrals "
                    + "cancel on the same carrier."))),
            DescribeRole.Theorem))));
}
