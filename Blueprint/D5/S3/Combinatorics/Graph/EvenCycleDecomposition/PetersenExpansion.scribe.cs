using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EvenCycleDecomposition;

internal sealed class PetersenExpansionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/diko2026even");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The expanded Petersen graph supplies a cubic coloring obstruction and an explicit five-color decomposition certificate.",
        H("Petersen expansion and its edge gadgets"),
        Blocks(
            Paragraph(Text("Replace one Petersen vertex by a triangle and attach each of its three former neighbors to a different triangle vertex. This gives a cubic graph with 12 vertices and 18 edges. Retain each base edge and add a separate copy of the complete graph on seven vertices with one edge deleted. Attach the terminals of the deleted edge to the two base endpoints.")),
            Node("gadget-crossing", "crossing_iff", "The two attachments",
                "The cut of a gadget's seven vertices in the actual witness graph contains precisely its two attachments.", DescribeRole.Theorem),
            Node("gadget-interior", "inside_card", "Twenty edges in each gadget",
                "Each gadget has 20 internal graph edges. Its two attachments are outside this count.", DescribeRole.Theorem),
            Node("closed-gadget", "closure_iff", "Edges in the enlarged gadget",
                "The induced subgraph on a gadget and its two base endpoints contains the internal edges, the two attachments and the retained base edge.", DescribeRole.Theorem),
            Node("expanded-petersen-coloring", "no_proper_coloring", "The base has no proper three-edge coloring",
                "Every color in a proper three-edge coloring of the cubic base would cover each vertex once. At each uncovered vertex, the complete matching search can choose that color's incident edge. The eight enumerated perfect matchings intersect pairwise, so two disjoint color classes cannot occur.", DescribeRole.Theorem),
            Node("upper-cyclic-words", "upperCycles", "The sixty colored cyclic words",
                "Six lifted base cycles and three local six-cycles in each of the 18 gadgets give the ordered certificate. Each row records one color and a cyclic list of vertex labels.", DescribeRole.Definition),
            Node("edge-list-order", "edgeListOK", "Normalized edge lists",
                "For a list of pairs on any finite vertex interval, the test requires increasing endpoints in each pair and strictly increasing keys for successive pairs.", DescribeRole.Definition),
            Node("edge-coverage", "edgeCoverageOK_iff", "Exact multiplicities from the band checks",
                "Partition normalized edge pairs by the quotient of the first endpoint by twelve. The bands cover all 138 possible first endpoints. Checking list permutation separately in every band is equivalent to checking that the concatenated cycle-edge list is a permutation of the graph edge list.", DescribeRole.Theorem),
            Node("certificate-checked", "upperCertificateOK_checked", "The five-color certificate passes",
                "The displayed lists pass the checks for 414 edges, normalized order, degree six, cycle length and distinct vertices, and exact edge multiplicities. Each of the five colors occurs, and distinct cycles within each color are vertex-disjoint. The word and edge-set interpretation of these checks gives the colored decomposition of the witness.", DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
