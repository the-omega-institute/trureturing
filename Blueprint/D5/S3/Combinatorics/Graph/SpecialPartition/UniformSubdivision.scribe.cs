using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpecialPartition;

internal sealed class UniformSubdivisionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniformly subdividing every edge scales old-vertex distances",
        H("Uniform subdivision"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("edge-presentation"),
                DeclarationHandle.Create(Prefix + "EdgePresentation"),
                H("Oriented edge presentations"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "An edge index has left and right endpoints that are adjacent, and every adjacency "
                        + "has a representative in at least one of the two orientations."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("subdivision-vertex"),
                DeclarationHandle.Create(Prefix + "Vertex"),
                H("Subdivision vertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Vertices are the old vertices together with d − 1 interior positions for each edge "
                        + "index."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("old"),
                DeclarationHandle.Create(Prefix + "old"),
                H("Embedding old vertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "An old vertex occupies the left summand of the subdivision vertex type."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("subdivision-arc"),
                DeclarationHandle.Create(Prefix + "Arc"),
                H("Oriented chain steps"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "An arc goes from the left endpoint to the first interior position, between "
                        + "consecutive interior positions of the same edge, or from the last interior position "
                        + "to the right endpoint."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("subdivision-graph"),
                DeclarationHandle.Create(Prefix + "graph"),
                H("Subdivision graph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Subdivision adjacency is the symmetrization of the oriented chain steps."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("subdivision-edist-old"),
                DeclarationHandle.Create(Prefix + "subdivision_edist_old"),
                H("Scaled extended distance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For d ≥ 2, extended distance between old vertices is multiplied by d. Lifting walks "
                        + "gives the upper bound. Interpolating scaled distance labels from both endpoints "
                        + "bounds how fast distance can change along each subdivided edge. Projecting "
                        + "reachability back to the original graph handles infinite distances."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("subdivision-connected"),
                DeclarationHandle.Create(Prefix + "connected"),
                H("Connected subdivision"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For d ≥ 2, lifting core walks and joining each interior position to an endpoint "
                        + "preserves connectedness."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ordered-edge"),
                DeclarationHandle.Create(Prefix + "OrderedEdge"),
                H("Ordered edges"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "An ordered edge is an edge represented by its unique increasing endpoint pair."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ordered-presentation"),
                DeclarationHandle.Create(Prefix + "orderedPresentation"),
                H("Canonical ordered presentation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "orderedPresentation supplies the canonical edge orientation on a linearly ordered "
                        + "vertex type."))),
                DescribeRole.Definition))));
}
