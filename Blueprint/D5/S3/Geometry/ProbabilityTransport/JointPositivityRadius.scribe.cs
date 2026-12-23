using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointPositivityRadiusDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointPositivityRadius";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact coordinate bounds for automatic positivity with two conserved moments.",
        H("Budgets that preserve positivity on a finite carrier"),
        Blocks(Describe.Lean(
            DescribeId.Create("automatic-positivity-iff"),
            DeclarationHandle.Create(Gid + ".automatic_positivity_iff"),
            H("Coordinate depletion and positivity"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let h be a baseline on a finite set of real sites and let rho be "
                    + "a nonnegative budget. Every signed perturbation u with both its "
                    + "ordinary sum and its time-weighted sum zero and absolute sum at "
                    + "most rho satisfies h + u nonnegative on the sites exactly when "
                    + "each h(i) covers rho times the site's depletion coefficient.")),
                Paragraph(Text(
                    "With fewer than three sites the coefficient is zero. An interior "
                    + "site has coefficient one half. At an extreme site the coefficient "
                    + "is half the span of the other sites divided by the full span. "
                    + "The finite three-point theorem computes the largest depletion "
                    + "by pairing the error with the negative indicator of that site."))),
            DescribeRole.Theorem))));
}
