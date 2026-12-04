using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.OrderPolytope;

internal sealed class ConditionalWindowDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/OrderPolytope/ConditionalWindow";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Order slice gap identities give the normalized coordinate variance bound.",
        H("Variance from normalized order slice gaps"),
        Blocks(Describe.Lean(
            DescribeId.Create("variance-le-window-of-slice-gaps"),
            DeclarationHandle.Create(Module + ".variance_le_window_of_slice_gaps"),
            H("Variance from normalized order slice gaps"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                    Paragraph(Text("The normalized lower and upper order slice gaps supply the monotonicities in the "
                        + "weighted covariance bound. Positive interior slice mass, bounded measurable gaps, and "
                        + "the three gap moment identities give the normalized variance estimate."))),
            DescribeRole.Theorem))));
}
