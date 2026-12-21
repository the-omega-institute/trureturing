using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointCappedActiveBudgetSlopeDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointCappedActiveBudgetSlope";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At the saturated mass, the affine correction acts on two independently feasible choices.",
        H("Optimal affine slopes under a two-atom cap and mass limit"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("endpoint-chord-min-iff"),
                DeclarationHandle.Create(Gid + ".endpoint_chord_min_iff"),
                H("Minimizing the corrected endpoint chord"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On a closed interval of means, a minimum at the lower endpoint allows "
                    + "slopes at most the uncorrected endpoint secant. A minimum at the upper "
                    + "endpoint allows slopes at least the secant. An interior minimum forces "
                    + "equality, and a singleton interval allows every slope."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("minimizer-iff"),
                DeclarationHandle.Create(Gid + ".minimizer_iff"),
                H("Simultaneous optimality of addition and removal"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Assume positive capacities at zero and one, a positive common mass limit "
                    + "and a continuous concave readout on the unit interval. At any maximizing "
                    + "feasible chord-gap mean, an optimal slope maximizes the corrected readout "
                    + "on the carrier and minimizes its endpoint chord on the feasible mean "
                    + "interval. The same two conditions suffice. Saturating the common mass "
                    + "preserves the corrected payoff and allows the addition and removal to "
                    + "be tested independently."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sqrt-optimum"),
                DeclarationHandle.Create(Gid + ".sqrt_optimum"),
                H("Unique square-root slope at the clipped mean"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For the square-root readout, clip one quarter to the feasible mean "
                    + "interval. The unique minimizing slope is the reciprocal of twice the "
                    + "square root of that mean. The attained maximum is the saturated mass "
                    + "times the square root of the clipped mean less that mean."))),
                DescribeRole.Theorem))));
}
