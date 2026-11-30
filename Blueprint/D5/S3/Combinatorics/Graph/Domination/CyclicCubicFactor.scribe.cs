using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Domination;

internal sealed class CyclicCubicFactorDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Zeros/cosmealvarezzenteno2026dominationgalois");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A connected graph on nine vertices has an irreducible cubic factor of its "
            + "domination polynomial whose Galois group is cyclic of order three.",
        H("A cyclic cubic factor of a domination polynomial"),
        Blocks(Describe.Lean(
            DescribeId.Create("cyclic-cubic-domination-factor"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Domination/CyclicCubicFactor."
                + "cyclic_cubic_factor_of_connected_nine_vertex_graph"),
            H("Realization on nine vertices"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "Use the vertices 0 through 8 and the undirected edges "
                    + "(0,5), (0,6), (0,7), (1,6), (1,7), (1,8), (2,7), (3,8), (4,8), "
                    + "(5,7), (5,8) and (6,8). Every vertex is reachable from 0. "
                    + "Counting subsets that dominate the whole graph gives coefficients "
                    + "0, 0, 1, 10, 36, 67, 64, 33, 9, 1 in ascending degree order.")),
                Paragraph(Text(
                    "Over ℚ the domination polynomial is the product of the monic cubic "
                    + "g = X³ + 5X² + 6X + 1 and X² + 4X³ + 7X⁴ + 4X⁵ + X⁶. "
                    + "The rational-root test leaves only 1 and −1, neither of which is a root. "
                    + "If r denotes the adjoined root of g, the cubic splits with roots "
                    + "r, −(r + 2)² and r² + 3r − 1. The adjoined-root field is therefore a "
                    + "splitting field of degree three. In characteristic zero g is separable, "
                    + "and a group of order three is cyclic."))),
            DescribeRole.Theorem))));
}
