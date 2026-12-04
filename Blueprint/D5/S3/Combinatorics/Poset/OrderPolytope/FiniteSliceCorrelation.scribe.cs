using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.OrderPolytope;

internal sealed class FiniteSliceCorrelationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/OrderPolytope/FiniteSliceCorrelation";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform order slices satisfy finite truncation correlation.",
        H("Correlation for finite order slices"),
        Blocks(Describe.Lean(
            DescribeId.Create("orderslice-truncation"),
            DeclarationHandle.Create(Module + ".orderSlice_truncation"),
            H("Correlation for finite order slices"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                    Paragraph(Text("Uniform mass on order-preserving maps to a finite lattice satisfies the truncation "
                        + "inequality. The slice is closed under pointwise meet and join, so its indicator is log- "
                        + "supermodular. Applying the finite FKG inequality with the complement of the lower event "
                        + "yields the bound, including zero slice mass."))),
            DescribeRole.Theorem))));
}
