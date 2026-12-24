using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Forts;

internal sealed class ApexConnectionsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Forts/ApexConnections.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Changing edges among apices with common private leaf pairs preserves the minimal forts.",
        H("Connecting apices with private leaves"),
        Blocks(
            Node("private-leaf-invariance", "isMinimalFort_iff_of_privateLeaves",
                "Minimal forts under changes of apex edges",
                "Consider two decidable simple graphs on the same finite vertices. Their adjacency agrees whenever one endpoint is outside the chosen apex set. Each apex has two distinct private leaves shared by both graphs. A fort containing an apex contains both of its leaves, which themselves form a fort. Thus each minimal fort avoids the apices. Its fort condition, and the condition for every subset of it, use only unchanged adjacencies.",
                DescribeRole.Theorem),
            Node("minimal-forts-determine-parameters", "parameters_eq_of_minimalForts",
                "The three fort parameters depend only on minimal forts",
                "If the two graphs have the same inclusion-minimal forts, each fort in either graph contains a fort in the other. Shrinking the members of a packing preserves disjointness and cardinality because forts are nonempty. The same containment also preserves transversals and, by nonnegativity, the feasible fractional covers in both directions.",
                DescribeRole.Theorem),
            Node("apex-connection-vertices", "Vertex", "Vertices of the connected gadgets",
                "An index is paired with a vertex in its gadget. The gadget vertices consist of the apex, the old graph and two new leaves.",
                DescribeRole.Definition),
            Node("apex-connection-graph", "graph", "Gadgets joined at their apices",
                "Take disjoint copies of the apex gadget and add the edges of a simple connector graph between the apices.",
                DescribeRole.Definition),
            Node("apex-connection-adjacency", "adj_iff", "Adjacency within and between gadgets",
                "An edge is either internal to one gadget, or it joins two apices whose indices are adjacent in the connector graph.",
                DescribeRole.Theorem),
            Node("apex-connection-minimal-forts", "isMinimalFort_iff_disjointCopies",
                "Minimal forts of the disjoint gadgets",
                "Each apex still has its two private leaves. Only edges between apices change, so the graph has exactly the minimal forts of the disjoint union of the gadgets.",
                DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string name, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
