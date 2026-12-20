using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.OddIndependence;

internal sealed class CaroProblem37Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/OddIndependence/CaroProblem37.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/caro2025oddindependencefoundations");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The generalized Petersen graph GP(7,2) has maximum odd independent open neighborhoods.",
        H("An additional graph for Caro et al. Problem 37"),
        Blocks(
            Describe.Lean(DescribeId.Create("gp-graph"), DeclarationHandle.Create(Prefix + "gpGraph"),
                H("The graph GP(7,2)"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Take two copies of the integers modulo seven. On the outer ring, indices " +
                    "differ by ±1 across an edge. On the inner ring they differ by ±2. " +
                    "Each spoke joins the two vertices with the same index."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Prefix + "result"),
                H("Every open neighborhood attains the odd independence number three"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "GP(7,2) has fourteen vertices, is connected and triangle-free, and is " +
                        "regular of degree three. Every open neighborhood is odd independent of " +
                        "cardinality three. Every odd independent vertex set has cardinality at " +
                        "most three. The order distinguishes GP(7,2) from the ten-vertex Petersen " +
                        "graph, and nonbipartiteness excludes every complete bipartite graph.")),
                    Paragraph(Text(
                        "Triangle-freeness gives independence of open neighborhoods. Distinct " +
                        "vertices have at most one common neighbor, and the center itself has " +
                        "three neighbors in its neighborhood. These counts give odd independence.")),
                    Paragraph(Text(
                        "Two selected neighbors of a vertex force all three, since independence " +
                        "puts the vertex outside the set. For each proposed extra vertex, either " +
                        "it is adjacent to the selected neighborhood, or the enlarged set already " +
                        "contains two neighbors of a vertex whose forced neighborhood meets it " +
                        "by an edge. The ring adjacency equations restrict a nonconflicting extra vertex to " +
                        "offset ±3, except for two inner-ring vertices where the offset is ±1. " +
                        "For each orientation, the explicit forcing vertex is obtained by a ring step or spoke.")),
                    Paragraph(Text(
                        "If no vertex has two selected neighbors, the closed neighborhoods of the " +
                        "selected vertices are pairwise disjoint. Each has four vertices, so at " +
                        "most three fit. The five-edge closed walk through outer indices 0, 1, 2 and inner " +
                        "indices 2, 0 gives nonbipartiteness, and the outer ring with its spokes gives " +
                        "connectedness. This answers the existence question and gives an example " +
                        "satisfying conditions (i), (ii), and (iii). The general classifications " +
                        "in these three conditions remain open."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("caro-et-al-odd-independence-problem-37-existence"),
                    ResolutionKind.Proved)))));
}
