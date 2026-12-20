using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class SeparatedSurvivalResidualDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/SeparatedSurvivalResidual";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A separated time window gives an exact feasibility test for a prescribed survival residual.",
        H("Prescribed survival residuals on separated time intervals"),
        Blocks(Describe.Lean(
            DescribeId.Create("admissible-iff-cutoff-tests"),
            DeclarationHandle.Create(Gid + ".admissible_iff_cutoff_tests"),
            H("Feasibility from the zero threshold and the upper tail"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Fix a positive cutoff c. The correcting measure P is carried by (0,c] "
                    + "and the residual measure Q is carried by [c,∞). The residual R is the survival "
                    + "integral of an integrable signed profile under Q. The correcting profile "
                    + "must have zero signed mass, satisfy the cap and the two part budgets, and "
                    + "keep the absolute residual plus correction within the prescribed tolerance for every "
                    + "nonnegative threshold. The part budgets are nonnegative."),
                    Ref("D5/S3/Geometry/ProbabilityTransport/PrescribedSurvivalResidual")),
                Paragraph(Text(
                    "Every feasible profile leaves R(0) and all values R(t) for t ≥ c unchanged. "
                    + "At zero the kernel is one and the signed mass vanishes. At or above c the "
                    + "kernel vanishes throughout the correcting support. Conversely R is affine "
                    + "on [0,c], including its right endpoint. Its magnitude there is bounded by "
                    + "the larger endpoint magnitude. The zero correction therefore achieves the "
                    + "tolerance whenever the tests at zero and on [c,∞) hold. Both support conditions "
                    + "allow an atom at c.")),
                Paragraph(Text(
                    "Taking the tolerance to be ε − δ gives an exact margin test for each marginal "
                    + "whose correcting support lies below the same cutoff. This applies to a residual "
                    + "assigned to the complementary time interval."))),
            DescribeRole.Theorem))));
}
