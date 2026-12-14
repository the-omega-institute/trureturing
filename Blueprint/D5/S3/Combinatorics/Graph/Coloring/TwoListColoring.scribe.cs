using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class TwoListColoringDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/TwoListColoring.";
    private static readonly LibraryNoteRef Orientation =
        LibraryNoteRef.Create("D5/L/Combinatorics/cherkashingordeev2022listcolor");
    private static readonly LibraryNoteRef Santra =
        LibraryNoteRef.Create("D5/L/Combinatorics/santra2026cliquefree");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equal-list layers and Hall deficiency reduce fixed two-list coloring.",
        H("Fixed two-list coloring and triangle families"),
        Blocks(
            Paragraph(Text(
                "An edge family is a finite set of finite subsets of a vertex type. "
                + "A coloring makes a family nonmonochromatic if every edge contains two vertices "
                + "with different colors. A list coloring also chooses a color from the given list "
                + "at each vertex. The layer for a list P consists of all edges whose vertices all "
                + "have the list P. An ordinary two-coloring takes values in Bool.")),
            Describe.Lean(DescribeId.Create("equal-list-layers"),
                DeclarationHandle.Create(Prefix + "listColorable_iff_layers"),
                H("The fixed-list criterion with distinct representatives"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Orientation),
                Blocks(
                    Paragraph(Text(
                        "For any edge family and any assignment of lists of cardinality two, "
                        + "assume an injective map from the edges to vertices which sends each edge "
                        + "to a vertex it contains. A list coloring of the family exists if and "
                        + "only if every equal-list layer has an ordinary two-coloring.")),
                    Paragraph(Text(
                        "Each representative points to another vertex of its edge. For an edge "
                        + "with constant list, choose a vertex with opposite Boolean color in "
                        + "that layer. For an edge with different lists, choose a vertex with a "
                        + "different list from the representative. Stop an orbit at the first "
                        + "representative with different lists on its arc, or at a prescribed "
                        + "vertex in the extension version. At a stop with different lists, "
                        + "choose a color absent from the successor's list. On earlier equal-list "
                        + "arcs, flip both Boolean labels if the orbit stop requires it. Orbits "
                        + "without a stop use their original labels."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("santra-triangle-reduction"),
                DeclarationHandle.Create(Prefix + "santra_triangle_question_iff"),
                H("Reduction for Santra's clique-number-three case"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Santra),
                Blocks(
                    Paragraph(Text(
                        "Fix a finite vertex type and a color type with decidable equality. "
                        + "Quantify over graphs on that vertex type with clique number three, "
                        + "excluding an induced square, diamond, and chain of five triangles. "
                        + "The chain has triangles on the consecutive triples starting at "
                        + "0, 2, 4, 6, and 8 and exactly their edges. For every assignment of "
                        + "two-element lists, the requirement that all triangles admit a list "
                        + "coloring is equivalent to the following two requirements for each "
                        + "graph and assignment.")),
                    Paragraph(Text(
                        "Every equal-list layer of the triangle family has an ordinary two-coloring. "
                        + "Every selected triangle subfamily F with strict surplus admits a "
                        + "coloring from the original lists. Strict surplus means that for each "
                        + "proper subfamily D of F, the number of triangles in F outside D "
                        + "exceeds the number of vertices in the support of F outside the support "
                        + "of D. The support is the union of the family's triangles.")),
                    Paragraph(Text(
                        "In a minimal uncolorable family, maximize the number of edges minus "
                        + "the number of support vertices over subfamilies D. Hall's theorem "
                        + "provides representatives outside the support of D for the remaining "
                        + "edges. A proper maximizer could be colored by minimality, then "
                        + "extended without recoloring its support using the layer colorings. "
                        + "Thus, when every layer is two-colorable, a minimal obstruction must "
                        + "have strictly larger deficiency than each proper subfamily."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("strict-surplus-support"),
                DeclarationHandle.Create(Prefix + "strictSurplus_support_card_ge_thirteen"),
                H("Support bound for strict-surplus triangle families"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Santra),
                Blocks(
                    Paragraph(Text(
                        "In a graph of the Santra triangle class on a finite vertex type "
                        + "with decidable equality, every nonempty strict-surplus subfamily of "
                        + "its triangles has at least thirteen vertices in its support.")),
                    Paragraph(Text(
                        "Two distinct vertices cannot have two distinct common neighbors. The "
                        + "four vertices would induce a square, a diamond, or a four-clique, "
                        + "according to which diagonals are present. Strict surplus gives each "
                        + "support vertex at least two selected triangles, since removing its "
                        + "only triangle would lose a vertex. These triangles share only that "
                        + "vertex, so it has at least four neighbors in the support.")),
                    Paragraph(Text(
                        "Each neighbor of a fixed support vertex has at least two support "
                        + "neighbors outside the fixed vertex and its neighborhood. Those "
                        + "sets of length-two endpoints are pairwise disjoint by uniqueness "
                        + "of the common neighbor. Counting the fixed vertex, its neighbors, "
                        + "and these endpoints gives the bound."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("strict-surplus-support-thirty-four"),
                DeclarationHandle.Create(Prefix + "strictSurplus_support_card_ge_thirtyFour"),
                H("Thirty-four support vertices from ordered two-step paths"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Santra),
                Blocks(
                    Paragraph(Text(
                        "Every nonempty strict-surplus triangle subfamily in the Santra "
                        + "triangle class has at least 34 support vertices. The proof uses "
                        + "clique number three and the induced square and diamond exclusions.")),
                    Paragraph(Text(
                        "Let n be the number of support vertices, m the number of selected "
                        + "triangles, and d the number through a given vertex. Distinct "
                        + "triangles through that vertex are disjoint away from it, so the "
                        + "selected triangles give it exactly 2d neighbors. This gives "
                        + "2d(2d − 1) ordered pairs of distinct endpoints with that vertex "
                        + "as the middle. Each ordered pair has at most one common neighbor "
                        + "in the ambient graph, so the sum is at most n(n − 1).")),
                    Paragraph(Text(
                        "For integer d, (d − 3)(d − 4) is nonnegative, giving "
                        + "2d(2d − 1) ≥ 26d − 48. The incidences sum to 3m, and strict "
                        + "surplus at the empty subfamily gives m ≥ n + 1. Together these "
                        + "give n(n − 1) ≥ 30n + 78. If n ≤ 33, then n(n − 1) ≤ 32n, "
                        + "which would force 2n ≥ 78."))),
                DescribeRole.Theorem))));
}
