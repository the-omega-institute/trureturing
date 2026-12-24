using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimensionSeven;

internal sealed class SevenAdjacencyRealizationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/khanhayathaidar2026adjacencyjoins");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Five-point blocks determine the adjacencies of the vertices forced into a join generator.",
        H("Graph realization of separated five-point blocks"),
        Blocks(
            Node("H77", "The 42-vertex graph H₇,₇",
                "Use seven rows of six vertices each. Two vertices are adjacent when their rows differ and either their columns differ or both columns are zero. With r rows and c other columns besides column zero, distinct vertices have at least min(r + 1, 2c) distinguishers. For a same-row pair, the endpoints and the other entries in one nonzero endpoint column supply r + 1 witnesses. For a different-row pair, each endpoint row supplies the c entries outside the opposite endpoint column. In H₇,₇ this gives at least eight distinguishers. A vertex’s own row supplies six nonneighbors, including itself.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("realization", "Graph from a block family",
                "Completely join m copies of the 42-vertex graph. Add a clique with one vertex per block and make each block vertex adjacent to every gadget point outside its block.",
                DescribeRole.Definition),
            Node("BlockConditions", "Conditions on the blocks",
                "Every block contains five points, distinct blocks share at most one point, and each block meets each gadget in at most one point.",
                DescribeRole.Definition),
            Node("family_blocks_conditions", "Conditions for a finite set of blocks",
                "Equip a finite set of five-point blocks with pairwise intersection at most one and at most one point from any gadget per block. Indexing the family by membership gives the three conditions."),
            Node("join_generator", "A feasible 7-generator for the join",
                "For a finite indexed family satisfying the block conditions, all realized graph vertices together with the apex form a 7-adjacency generator. In the base graph the gadget points already distinguish all old pairs. Each apex comparison has at least seven distinguishers in the full join."),
            Node("adim_base_le", "Base generator of size 42m",
                "For a finite indexed family satisfying the block conditions, the 7-adjacency dimension of the realized graph is at most 42m, the size of the set of gadget vertices."),
            Node("adim_excess_ge", "The block vertices and apex are forced",
                "For a nonempty finite indexed family satisfying the block conditions, the excess of the join is at least the block count plus one minus 42m, with subtraction truncated at zero. Comparing a block vertex with the apex gives exactly seven distinguishers. These are the five points, the block vertex and the apex. Every join generator must contain them."))));

    private static DocumentBlock Node(string name, string title, string explanation,
        DescribeRole role = DescribeRole.Theorem, AssessedProvenance? provenance = null) =>
        Describe.Lean(DescribeId.Create("seven-adjacency-realization-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.WithoutFormula(),
            provenance ?? AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(explanation))), role);
}
