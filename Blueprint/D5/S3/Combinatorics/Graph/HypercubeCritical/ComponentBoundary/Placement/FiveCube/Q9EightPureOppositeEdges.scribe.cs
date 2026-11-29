using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube;

internal sealed class Q9EightPureOppositeEdgesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The transverse joint budget excludes two disjoint opposite-colour pure edges.",
        H("Opposite-colour edges among eight pure fibres"),
        Blocks(
            Paragraph(Text("In Hong, Wu and Xia's Problem 2, consider the 258-vertex candidate in the five-axis contact geometry. Cubic regularity puts 129 vertices in each parity. Weighting the chosen parity twice and the other parity once gives a total of 387. https://arxiv.org/html/2610.09483v1#Thmproblem2")),
            Describe.Lean(
                DescribeId.Create("q9-eight-pure-opposite-edges"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9EightPureOppositeEdges.no_disjoint_edges_of_geometry"),
                H("Opposite-colour edges in eight pure fibres must meet"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A subcubic five-axis fibre with fifteen or more chosen vertices has no opposite-parity vertices. Any opposite vertex would have at least four neighbours in the chosen bank. If a pure interior has all sixteen chosen vertices, cubicity sends forty-eight transverse edges into the opposite banks of its four pure neighbours. The receiving capacity bounds the global joint sum by 384, so each pure interior contributes at most thirty.")),
                    Paragraph(Text("The two inactive coordinates act by a double flip. The chosen banks across an opposite-colour edge occupy disjoint collections of its two-point orbits and use at most sixteen slots in total. Each such edge contributes at most fifty to the joint sum. Two disjoint edges, the other four pure fibres, and eight mixed fibres together contribute at most 386."))),
                DescribeRole.Theorem)),
        []));
}
