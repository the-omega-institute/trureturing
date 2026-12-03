using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon;

internal sealed class OctagonPlaneDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Plane";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The regular octagon norm and its four-facet frame.",
        H("The octagon frame"),
        Blocks(
            Describe.Lean(DescribeId.Create("facets"), DeclarationHandle.Create(Module + ".norm_le_iff"),
                H("Four unsigned facets"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The octagon norm is the maximum of the absolute evaluations along the four unsigned unit normals. Including the opposite normals gives the same norm as the maximum of eight signed evaluations."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("frame"), DeclarationHandle.Create(Module + ".synthesize_facets"),
                H("Frame identity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Taking half the sum of the four normal vectors weighted by their evaluations reconstructs the original point. The sum of their four rank-one matrices is twice the identity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("synthesis"), DeclarationHandle.Create(Module + ".norm_synthesize_le"),
                H("Norm of synthesis"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A scalar vector with each coordinate in the unit interval synthesizes to a plane vector of octagon norm at most (1 + √2)/2."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("split"), DeclarationHandle.Create(Module + ".signedFacet_split"),
                H("Conservation across two turns"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An incoming signed normal is the sum of the normal turned by 90 degrees and √2 times the normal turned by −45 degrees. This identity applies to every heading."))), DescribeRole.Theorem))));
}
