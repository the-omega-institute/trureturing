using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon;

internal sealed class OctagonScalarDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Scalar";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A scalar potential with unit residual and prescribed zero values on an old clique.",
        H("Pinned scalar reconstruction"),
        Blocks(
            Describe.Lean(DescribeId.Create("pin"), DeclarationHandle.Create(Module + ".exists_pinned_scalar_fit"),
                H("Shortest walks from the old clique"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Give each directed edge cost one plus its scalar gain. Unit triangle curl bounds the gain around a chordal cycle by its length minus two. Closing a path between old vertices with their old edge shows that every walk between old vertices has nonnegative cost. The infimum of costs from the old clique is zero there and satisfies both directed edge inequalities. Components disjoint from the old clique use the scalar chordal fit."))), DescribeRole.Theorem))));
}
