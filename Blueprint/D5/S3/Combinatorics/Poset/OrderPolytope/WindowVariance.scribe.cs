using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.OrderPolytope;

internal sealed class WindowVarianceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/OrderPolytope/WindowVariance";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Monotone slice gaps bound the variance by moments of the insertion window.",
        H("Variance from two weighted covariances"),
        Blocks(Describe.Lean(
            DescribeId.Create("variance-le-window-of-monotone-gaps"),
            DeclarationHandle.Create(Module + ".variance_le_window_of_monotone_gaps"),
            H("Variance from two weighted covariances"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                    Paragraph(Text("For a coordinate supported in the open unit interval, oppositely monotone normalized "
                        + "gaps give two weighted covariance inequalities. The two gap mean identities and the "
                        + "quadratic gap moment bound variance divided by the mean times one minus the mean by the "
                        + "window second moment divided by three times its mean."))),
            DescribeRole.Theorem))));
}
