using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.CleanHandshake;

internal sealed class CleanHandshakeCubicAsymptoticDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The normalized cubic glove maximum converges to one half given approximate internal bisections.",
        H("The cubic extremal glove maximum"),
        Blocks(
            Node("fresh-gloves", "Existence of a finite clean cost", "exists_clean_cost_le_edges",
                "For every finite edge set a fresh glove per edge gives an attained clean cost at most the number of edges.", DescribeRole.Theorem),
            Node("least-cost", "Attainment of the minimum", "gloveNumber_isLeast",
                "The glove number is the least member of the set of actual clean schedule costs.", DescribeRole.Theorem),
            Node("side-count", "Side-count lower bound", "twice_gloveNumber_ge_card",
                "For a finite graph without isolated vertices, its order is at most twice the glove number. Persistence of direct-touch labels gives a unique player per touched side.", DescribeRole.Theorem),
            Node("admissible-orders", "Admissible cubic orders", "admissibleOrders",
                "The admissible orders are the even natural numbers at least four.", DescribeRole.Definition),
            Node("order-existence", "Orders of cubic graphs", "admissible_iff_cubic",
                "For every positive n, n is admissible exactly when a simple cubic graph exists on Fin n. K4 and the product of a cycle of length at least three with K2 realize all admissible orders. Degree sum and simplicity give the converse.", DescribeRole.Theorem),
            Node("values", "Attained cubic values", "cubicGloveValues",
                "The glove numbers of all simple three-regular graphs on Fin n, including disconnected graphs.", DescribeRole.Definition),
            Node("maximum", "Extremal glove number", "cubicGloveMax",
                "The supremum of the attained cubic value set.", DescribeRole.Definition),
            Node("greatest", "Attained maximum", "cubicGloveMax_isGreatest",
                "At each admissible order the cubic glove maximum is the greatest member of the attained value set.", DescribeRole.Theorem),
            Node("order-four", "Order four", "cubicGloveMax_four",
                "The cubic maximum at order four is three, since every cubic graph of that order is complete.", DescribeRole.Theorem),
            Node("normalized", "Normalized maximum", "normalizedCubicGloveMax",
                "The real-valued cubic maximum divided by n.", DescribeRole.Definition),
            Node("lower", "Normalized lower bound", "half_le_normalizedCubicGloveMax",
                "At every admissible order the normalized maximum is at least one half.", DescribeRole.Theorem),
            Node("crossing-neighbors", "Crossing neighbors", "crossingNeighbors",
                "The neighbors of a vertex with a different Boolean color.", DescribeRole.Definition),
            Node("exceptional", "Exceptional vertices", "badVertices",
                "The vertices having strictly more than one crossing neighbor.", DescribeRole.Definition),
            Node("crossing-edges", "Crossing edges", "crossingEdges",
                "The graph edges whose endpoints have distinct colors.", DescribeRole.Definition),
            Node("omitted-edges", "Omitted crossing edges", "omittedCrossingEdges",
                "The crossing edge set minus the selected edge set.", DescribeRole.Definition),
            Node("matching", "Matching predicate", "IsMatching",
                "Two selected edges with a shared vertex are equal.", DescribeRole.Definition),
            Node("bisection", "Bisection predicate", "IsBisection",
                "The two Boolean color classes have equal size.", DescribeRole.Definition),
            Node("internal", "Internal cubic vertex", "internal_iff_crossing_le_one",
                "In a cubic graph, for any Boolean coloring and any vertex, having at least half of its neighbors on the same side is equivalent to having at most one crossing neighbor.", DescribeRole.Theorem),
            Node("repair-count", "Exceptional-edge repair count", "crossing_matching_repair_count",
                "For every finite cubic graph and Boolean coloring, a matching contained in the crossing edges omits at most three times the number of exceptional vertices. Remove every crossing edge incident to an exceptional vertex, each of which has exactly three incident edges.", DescribeRole.Theorem),
            Node("boolean-repair", "Boolean bisection bound", "gloveNumber_le_crossing_matching",
                "For a finite graph with an equal Boolean bisection and a matching of crossing edges, the glove number is at most half the order plus the number of omitted crossing edges.", DescribeRole.Theorem),
            Node("premise", "Approximate internal bisections", "ApproximateInternalBisection",
                "For every real delta strictly between zero and one, a threshold N works for every admissible n at least N and every cubic graph on Fin n. There is an equal Boolean bisection with at most delta times n exceptional vertices. This specializes the internal part of Anastos, Cooley, Kang and Kwan, Theorem 1.4.", DescribeRole.Definition),
            Node("epsilon", "Uniform error bound", "cubicGloveMax_epsilon",
                "Assume ApproximateInternalBisection. For every positive real epsilon, a threshold N works at every admissible order n at least N. Every cubic graph on Fin n has normalized glove number strictly below one half plus epsilon, and the attained normalized maximum lies between one half inclusive and one half plus epsilon exclusive. Use delta equal to the minimum of epsilon divided by four and one half, then apply the matching repair count.", DescribeRole.Theorem),
            Node("filter", "Admissible-order filter", "admissibleAtTop",
                "The intersection of the atTop filter and the principal filter of admissible cubic orders.", DescribeRole.Definition),
            Node("nontrivial", "Unbounded admissible orders", "admissibleAtTop_neBot",
                "The admissible-order filter is nontrivial because each natural threshold N has an admissible order 2(N+2) beyond it.", DescribeRole.Theorem),
            Node("limit", "Convergence to one half", "normalizedCubicGloveMax_tendsto",
                "Assuming ApproximateInternalBisection, the normalized cubic glove maximum tends to one half along the admissible-order filter by the uniform upper estimates and the lower bound.", DescribeRole.Theorem),
            Node("limsup", "Cubic Problem 2", "normalizedCubicGloveMax_limsup",
                "Assuming ApproximateInternalBisection, the limsup of the normalized cubic glove maximum along the admissible-order filter is one half. The paper proof supplies this explicit premise from the published Theorem 1.4.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string name, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Combinatorics/byrne2026cleanhandshake"), LibraryNoteRef.Create("D5/L/Asymptotics/anastos2025partitioning")),
            Blocks(Paragraph(Text(prose))), role);
}
