using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope;

internal sealed class QuadraticCutoffPowerRemainderDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffPowerRemainder";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The faster-vanishing side determines the order of the correction to the quadratic envelope.",
        H("Power asymptotics at the quadratic removal cutoff"),
        Blocks(Describe.Lean(
            DescribeId.Create("quadratic-cutoff-boundary-power-remainder"),
            DeclarationHandle.Create(Gid + ".quadratic_cutoff_boundary_power_remainder"),
            H("The leading correction to the fixed-tail quadratic"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let f be a continuous nonnegative density on [−1,1]. Fix an interior cutoff r, "
                    + "let B be the cap mass of (r,1], let M be its first moment, and write b = 1−r. "
                    + "For the budget-B envelope H of the readout −x², the quadratic "
                    + "Q(z) = H(b) + M(z−b) + (B/4)(z²−b²) agrees with H for b ≤ z < 2.")),
                Paragraph(Text(
                    "Suppose f(−1+t)/t^(pL−1) tends to cL > 0 and f(r+t)/t^(pR−1) tends to cR > 0 "
                    + "as t decreases to zero, where pL,pR ≥ 1. Put p = max(pL,pR), and let s be the sum "
                    + "of (ci/pi)^(−1/pi) over the sides with pi = p. Then "
                    + "(H(b−t)−Q(b−t))/t^(p+1) tends to (r+1)s^(−p)/(p+1).")),
                Paragraph(Text(
                    "The qualifying cutoffs move to the right by nonnegative lengths whose sum is t. "
                    + "Both increments of the cap primitive equal the transferred mass. Integrating "
                    + "each density gives primitive coefficient ci/pi. Dividing each length by the "
                    + "mass to the power 1/p shows that only the sides with pi = p contribute to their sum.")),
                Paragraph(Text(
                    "The difference of the transferred first moments divided by the mass tends "
                    + "to the cutoff separation r+1. This difference is the derivative of "
                    + "H(b−t)−Q(b−t) with respect to t. The derivative ratio therefore gives the "
                    + "displayed limit. If a density has a gap immediately to the right of its "
                    + "cutoff, the corresponding strictly positive power coefficient hypothesis fails.")),
                Paragraph(Text(
                    "At r = 0, f(x) = x² has a correction of order four with coefficient 1/12. "
                    + "The density f(x) = (1+x)|x| has tied primitive exponents and a correction "
                    + "of order three with coefficient 1/24."))),
            DescribeRole.Theorem))));
}
