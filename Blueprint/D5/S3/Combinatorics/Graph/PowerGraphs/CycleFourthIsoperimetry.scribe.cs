using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PowerGraphs;

internal sealed class CycleFourthIsoperimetryDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthIsoperimetry.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/AdjacencyProduct/vasilev2026cyclepowers");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact induced-edge maximum and its equality cases in the fourth power of a cycle.",
        H("Edge isoperimetry in the fourth power of a cycle"),
        Blocks(
            Paragraph(Text("Vasilev asks for the classification of maximizers after Theorem 1 on printed page 79. "
                + "Here the power is four, the length is at least ten and both colors occupy at least five vertices.")),
            Node("edgeCount", "Induced edge count", DescribeRole.Definition,
                "The fourth power joins distinct vertices at cycle distance at most four. Edges are counted without orientation."),
            Node("IsAntipodalTransversal", "Antipodal transversal", DescribeRole.Definition,
                "At length ten, the shift by five exchanges the two vertices of each antipodal pair."),
            Node("classification", "The upper bound and equality cases", DescribeRole.Theorem,
                "For each selected vertex, its four preceding positions give four candidates. The selected predecessors "
                + "count induced edges once and the unselected predecessors contribute to the deficit. At lengths at least "
                + "eleven, a noninterval has at least two zero-to-one transitions, so the cyclic certificate forces deficit "
                + "at least eleven. An interval has deficit ten. At length ten, the only nonedges join antipodal pairs, "
                + "so a five-set has ten edges precisely when it meets each antipodal pair once."),
            Node("attains_bound", "Attainment at every admissible size", DescribeRole.Theorem,
                "The initial interval of the given size attains the bound, including at length ten.")),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Combinatorics/Graph/PowerGraphs/CycleCubeIsoperimetry")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthCertificate")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Combinatorics/Graph/ZeroForcing/GridPowerZeroForcingRefutation"))
        ]));

    private static DocumentBlock Node(string name, string title, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create("cycle-fourth-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.FromLean(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);
}
