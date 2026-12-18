using F = StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ModularEdgeColoring;

internal sealed class ColoringDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/ModularEdgeColoring/Coloring.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/guowu2026modular");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Modular colors and the bipartite lower bound",
        H("Modular colors and the bipartite lower bound"),
        Blocks(
            Describe.Lean(DescribeId.Create("coloring-1-colorclass"),
                DeclarationHandle.Create(Owner + "colorClass"), H("Spanning color subgraph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("The vertex set stays fixed. An unordered edge belongs to this subgraph precisely when its label is the specified color."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("coloring-2-ismodularedgecoloring"),
                DeclarationHandle.Create(Owner + "IsModularEdgeColoring"), H("Modular edge coloring"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Each local color degree is zero or congruent to one modulo the modulus."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("coloring-3-colorclass-le"),
                DeclarationHandle.Create(Owner + "colorClass_le"), H("Color subgraphs lie in the original graph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Every edge in a color subgraph comes from the underlying graph."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coloring-4-sum-color-degrees"),
                DeclarationHandle.Create(Owner + "sum_color_degrees"), H("Sum of local color degrees"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The fibers of the incident-edge label partition the neighbors of a vertex."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coloring-5-bipartite-lower-bound"),
                DeclarationHandle.Create(Owner + "bipartite_lower_bound"), H("Palette lower bound with independent parts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let k be at least two and t be any natural number. Suppose the bipartition has parts X and Y of sizes 2k−t and 2k, with t vertices of degree 2k in X and all other vertices of the two parts of degree k. A modular edge coloring then needs at least k plus the ceiling term with numerator t(k−t) and denominator 2k−t, using natural subtraction. For 0 < t < k this is the bipartite case of Guo–Wu Lemma 3.1. The repository extends the bound to t = 0 and k ≤ t. The sharpness theorem uses 0 < t < k.")),
                    Paragraph(Text("When t < k and the palette has fewer than 2k colors, the degree counts force exactly k colors at each vertex of X and Y. Each of the t high-degree vertices in X adds one heavy contribution of k to one color, and every color appearing at a vertex of Y contributes one to its degree there. Equality of the two color degree sums gives the column capacity on X. Summing the missing occurrences over the heavy colors yields the ceiling bound. A palette of at least 2k colors already meets the bound.")),
                    Paragraph(Text("When k ≤ t, the numerator is zero. Since Y has 2k vertices, it contains a vertex of degree k. Each color contributes at most one there by the modular rule and the degree bound, so this vertex uses k distinct colors."))),
                DescribeRole.Theorem)
        ),
        [
        ]));
}
