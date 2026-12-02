using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon;

internal sealed class OctagonProjectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The four unsigned facets give an isometric embedding of the octagon plane in the four-dimensional supremum norm space.",
        H("The octagon projection constant"),
        Blocks(
            Describe.Lean(DescribeId.Create("projection"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Projection.octagon_projection_constant"),
                H("Least left-inverse norm"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The frame synthesis is a linear left inverse of norm at most (1 + √2)/2.")),
                    Paragraph(Text("For any left inverse, the sum of its column vectors paired with the corresponding normals is the trace of the identity, namely two. Applying the left inverse to the four sign rows of the normal Gram matrix and summing their corresponding facet evaluations gives 2(1 + √2). Each sign row has supremum norm at most one, so the sum is bounded by four times the operator norm."))),
                DescribeRole.Theorem))));
}
