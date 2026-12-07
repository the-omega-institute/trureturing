using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.OrderPolytope;

internal sealed class CubicalSliceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/OrderPolytope/CubicalSlice";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cubical integration transfers finite correlation to real order slices.",
        H("Correlation for real order slices"),
        Blocks(Describe.Lean(
            DescribeId.Create("integral-orderslice-truncation"),
            DeclarationHandle.Create(Module + ".integral_orderSlice_truncation"),
            H("Correlation for real order slices"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                    Paragraph(Text("Lebesgue integration on an equal-volume cubical grid gives weighted sums over finite "
                        + "order slices. The grid indicators converge almost everywhere away from the coordinate "
                        + "and comparison boundaries. Dominated convergence transfers the finite truncation "
                        + "inequality to the real slice."))),
            DescribeRole.Theorem))));
}
