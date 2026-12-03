using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chromatic;

internal sealed class CommonEdgeBooksDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Chromatic/CommonEdgeBooks";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/zhangdong2026welsh");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Common-edge triangle and pentagon books have explicit chromatic polynomials and a sharp parity criterion at their clique threshold.",
        H("Chromatic log-concavity for common-edge books"),
        Blocks(
            Describe.Lean(DescribeId.Create("common-edge-books"),
                DeclarationHandle.Create(Owner + ".common_edge_books"),
                H("Coloring polynomial and midpoint inequality"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For arbitrary natural m and n, start with an edge uv. "
                        + "Add m paths of length two and n paths of length four from u to v, using disjoint "
                        + "interiors and adding only the path edges. Together with uv these give triangle "
                        + "and pentagon pages. The graph is connected and has 2 + m + 3n vertices. "
                        + "Its clique number is 3 if m is positive and 2 otherwise. If n is positive "
                        + "the graph contains an induced pentagon and is nonchordal. "
                        + "When m = 0 its edge count is 1 + 4n and its cycle rank is n.")),
                    Paragraph(Text("The polynomial P(X) = X(X - 1)(X - 2)^m[(X - 2)((X - 1)^2 + 1)]^n "
                        + "is the unique real polynomial whose value at every natural q counts proper "
                        + "colorings by q labeled colors, including q = 0 and q = 1. For q = k + 2, "
                        + "the common edge has (k + 2)(k + 1) colorings and each triangle has k "
                        + "extensions. Given the edge colors, classify the middle vertex of a pentagon's "
                        + "length-four path by whether its color matches either endpoint. The two "
                        + "matching cases each contribute k(k + 1) side choices, and the k other "
                        + "colors each contribute k². This gives k[(k + 1)^2 + 1] choices per pentagon. "
                        + "The interiors are independent once the edge colors are fixed.")),
                    Paragraph(Text("Write Δ(x) = P(x)^2 - P(x - 1)P(x + 1). The condition Δ(x) ≥ 0 "
                        + "at every real x at least the clique number is equivalent to m > 0, "
                        + "n = 0, or n odd. For all m and n the inequality is strict at every real "
                        + "x ≥ 3. For m = 0 and odd n it is strict for x > 2. At x = 2 there "
                        + "is equality whenever at least one page is present. With no pages "
                        + "the single-edge polynomial is X(X - 1) and Δ(x) = 2x(x - 1). "
                        + "For m = 0 and positive even n, Δ(5/2) is negative.")),
                    Paragraph(Text("At and above 3, the shifted linear and quadratic "
                        + "factors satisfy the weak midpoint inequality with nonnegative endpoint "
                        + "products, including at 3. The factor x supplies strictness. "
                        + "For 2 < x < 3 the single pentagon factor at x - 1 is negative, so an odd "
                        + "number of pages makes the endpoint product negative. For positive even n "
                        + "the ratio of the endpoint pentagon factor product to the midpoint "
                        + "pentagon factor squared at 5/2 is 435/169. The strict reverse inequality "
                        + "holds for n = 2 and persists for every larger even n.")),
                    Paragraph(Text("Taking one triangle and any positive number of pentagons gives "
                        + "nonchordal graphs of unbounded order satisfying strict inequality from "
                        + "their clique number 3. These common-edge books supply classes for "
                        + "Zhang and Dong's Problem 6."))),
                DescribeRole.Theorem))));
}
