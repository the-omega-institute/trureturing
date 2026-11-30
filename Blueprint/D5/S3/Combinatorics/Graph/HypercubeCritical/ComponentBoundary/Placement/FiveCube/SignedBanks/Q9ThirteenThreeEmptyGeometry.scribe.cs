using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks;

internal sealed class Q9ThirteenThreeEmptyGeometryDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three empty chosen fibres are impossible when the other thirteen are pure.",
        H("Excluding three empty chosen fibres"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-thirteen-pure-three-empty-exclusion"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenThreeEmptyGeometry.no_thirteen_pure_three_empty"),
                H("Thirteen pure fibres exclude three empty chosen fibres"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Hong, Wu and Xia’s Problem 2 asks for the two-component sensitivity of the nine-cube. https://arxiv.org/html/2610.09483v1#Thmproblem2")),
                    Paragraph(Text("Each five-dimensional fibre has at most seventeen vertices, so a union with at least 258 vertices has at least three in every fibre. An empty chosen bank must therefore receive opposite vertices from three transverse neighbours of one colour.")),
                    Paragraph(Text("Each colour occupies at least six chosen banks. With thirteen pure banks, the smaller support has exactly six. Translations and axis permutations put the three empty masks into six possible configurations.")),
                    Paragraph(Text("The required receivers and exterior signed rows leave seven colourings after the elementary screen. In each colouring a linear combination of exterior Huang rows forces a chosen bank to vanish modulo three. The proof applies to any choice of the transverse axes."))),
                DescribeRole.Theorem)),
        []));
}
