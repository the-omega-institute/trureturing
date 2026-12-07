using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ArcSemigroup;

internal sealed class DirectedPebbleReductionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction";
    private static readonly LibraryNoteRef Cameron = LibraryNoteRef.Create("D5/L/Semigroups/cameron2017arcsemigroups");
    private static readonly LibraryNoteRef Nebel = LibraryNoteRef.Create("D5/L/Rewriting/nebel2024directedpebbles");
    private static readonly LibraryNoteRef KornhauserMillerSpirakis =
        LibraryNoteRef.Create("D5/L/Rewriting/kornhausermillerspirakis1984pebblemotion");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Arc word compression reduces to the undirected cubic pebble bound.",
        H("From undirected pebble motion to polynomial arc words"),
        Blocks(
            Describe.Lean(DescribeId.Create("reverse-hole-step"), DeclarationHandle.Create(Module + ".reverse_holeStep"),
                H("Reversing one directed hole move"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Nebel),
                Blocks(
                    Paragraph(Text("Let G be a directed graph on a finite vertex type with decidable equality and directed reachability between every ordered pair of vertices. For any label type and any legal HoleStep from f to g, there is a directed HoleStep walk from g back to f of length at most n², where n is the number of vertices. The theorem does not require the label type to be finite or the placements to be injective.")),
                    Paragraph(Text("A simple directed cycle containing the prescribed arc has d ≤ n vertices. Starting from a vacancy, a sweep visits predecessors around the cycle, moving an occupied predecessor into the vacancy and skipping empty predecessors. The prescribed move starts the first sweep. Each sweep advances all occupied positions and their labels by one vertex. If k positions are occupied before the move, then k < d and the remaining part of d sweeps takes dk−1 moves. Every label returns to its exact initial position."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bidirected-graph"), DeclarationHandle.Create(Module + ".bidirected"),
                H("The bidirected graph"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("View a simple undirected graph as a digraph with an arc in each direction of every edge. A HoleStep on this digraph moves a pebble along an edge to a vacant vertex when the placement is injective."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("undirected-cubic-premise"), DeclarationHandle.Create(Module + ".UndirectedEqualOccupiedCubic"),
                H("Uniform undirected cubic premise"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(KornhauserMillerSpirakis),
                Blocks(
                    Paragraph(Text("One natural constant C must work for all vertex counts n and label counts p with 0 < p < n, all connected simple undirected graphs on Fin n, and all injective placements f and g of Fin p on that graph. If f and g have equal occupied sets and g is reachable from f by adjacent single-pebble moves into vacancies, there is such a walk to the exact labeled endpoint g of length at most Cn³. Intermediate occupied sets may vary.")),
                    Paragraph(Text("Theorem 2 of Kornhauser, Miller and Spirakis, §2.4, p. 247, supplies this premise in the literature. Its upper bound applies to reachable labeled placements even when the two occupied sets differ."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("directed-fifth-power"), DeclarationHandle.Create(Module + ".pebbleBound_of_undirected"),
                H("Conditional directed fifth-power bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Nebel, KornhauserMillerSpirakis),
                Blocks(
                    Paragraph(Text("If C satisfies the undirected cubic premise, then PebbleBound (C+1) holds. For finite vertex and label types, a loopless strongly connected digraph, an injective starting placement and any endpoint reachable by directed HoleSteps, a walk between the exact placements has length at most (C+1)n⁵. Empty or full placements admit the zero-length walk to their only reachable endpoint.")),
                    Paragraph(Text("In the underlying connected simple graph, align the target's occupied set with the source's. Each exchange from a surplus occupied site to a deficit follows a simple path, uses each edge once and preserves internal occupancy. There are at most n exchanges of length at most n−1. Apply the cubic bound to the aligned labeled target, then reverse the alignment to reach the original target. Each undirected step follows a directed arc or is the inverse of a legal move in the opposite direction. The square bound on reversal gives the fifth power."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("conditional-polynomial-word-length"), DeclarationHandle.Create(Module + ".result"),
                H("Conditional polynomial arc-word length"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Cameron, Nebel, KornhauserMillerSpirakis),
                Blocks(
                    Paragraph(Text("If a uniform natural C satisfies UndirectedEqualOccupiedCubic C, then PolynomialWordLength holds. For every n ≥ 2, every loopless digraph on Fin n and every generated transformation f, a nonempty word of legal arcs evaluates left to right from the identity to the full map f. Combining the directed bound with PolynomialBound.polynomial_word_bound gives length at most (C+2)n⁷.")),
                    Paragraph(Text("The undirected cubic diameter theorem remains an explicit premise in Lean. The sixth-power estimate from separately scheduling the intervals in each strongly connected component belongs to the paper argument."))),
                DescribeRole.Theorem))));
}
