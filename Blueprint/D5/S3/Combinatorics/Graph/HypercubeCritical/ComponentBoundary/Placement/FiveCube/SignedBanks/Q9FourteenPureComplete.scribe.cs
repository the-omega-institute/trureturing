using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks;

internal sealed class Q9FourteenPureCompleteDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fourteen pure fibres are impossible in the 258-vertex two-inactive-axis branch.",
        H("Excluding fourteen pure fibres"),
        Blocks(
            Paragraph(Text("This is a branch of Hong, Wu and Xia’s Problem 2 on the graph sensitivity of the nine-cube. https://arxiv.org/html/2610.09483v1#Thmproblem2")),
            Describe.Lean(
                DescribeId.Create("q9-fourteen-pure-complete-exclusion"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureComplete.no_fourteen_pure"),
                H("Fourteen pure fibres are impossible with two inactive free axes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Consider the five-free-axis branch with 258 vertices. Assume the two components are separated, balanced, and cubic. At the chosen parity, all distance-two contacts use a transverse coordinate, and two free axes are absent from those contacts.")),
                    Paragraph(Text("The transverse cube action and integer incidence inequalities leave six layouts. One has a three-leaf prism obstruction. Three use finite vertex certificates for cubicity, separation, and chosen parity.")),
                    Paragraph(Text("In another layout the red supported eigenspace modulo three has dimension one. Five same-parity banks have identical free-word sets. Each of two exterior banks receives exactly the intersection of its three sources, so those two opposite counts equal a common chosen count. In the last layout, two signed row cancellations give the same conclusion for three blue sources and one receiver. The resulting equalities contradict the direction-resolved cubic incidence bounds."))),
                DescribeRole.Theorem)),
        []));
}
