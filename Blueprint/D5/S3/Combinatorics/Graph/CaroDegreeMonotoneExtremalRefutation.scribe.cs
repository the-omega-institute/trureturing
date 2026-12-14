using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph;

internal sealed class CaroDegreeMonotoneExtremalRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CaroDegreeMonotoneExtremalRefutation.";
    private static readonly LibraryNoteRef CaroTuza =
        LibraryNoteRef.Create("D5/L/GraphInvariants/carotuza2026degreemonotone");
    private static readonly LibraryNoteRef CaroLauriZarb =
        LibraryNoteRef.Create("D5/L/GraphInvariants/carolaurizarb2014degreemonotone");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A 49-vertex connected graph with 1024 edges exceeds the distinct-part benchmark of 1021.",
        H("Degree-monotone paths and the distinct-part benchmark"),
        Blocks(
            Node("HasDegreeMonotonePathBound", "Degree-monotone path order",
                "A simple path has no repeated vertices. Compare the ambient degrees at every adjacent step, using weak inequalities in either direction. The order is the length of the walk's vertex list.",
                AssessedProvenance.FromLiterature(CaroTuza)),
            Node("ValidParts", "Distinct positive part sizes",
                "An admissible list has length r, sum n, strictly increasing entries and a positive first entry whenever the list is nonempty.",
                AssessedProvenance.FromLiterature(CaroTuza)),
            Node("crossEdges", "Cross-part edge sum",
                "Caro, Lauri, and Zarb, Proposition 3.4, sum the products of the sizes over every pair of distinct parts, counted once.",
                AssessedProvenance.FromLiterature(CaroLauriZarb)),
            Node("totalMinusWithin", "Edge count by subtraction",
                "Caro and Tuza count all unordered pairs of vertices and subtract the sum of the unordered pairs within each part.",
                AssessedProvenance.FromLiterature(CaroTuza)),
            Node("graphEdgeCounts", "Graph edge counts",
                "Take the edge counts on all simple graphs on Fin n satisfying the ambient-degree path bound and the specified graph condition. The uses below take all graphs or require connectedness.",
                AssessedProvenance.FromRepo()),
            Node("distinctPartEdgeCounts", "Benchmark edge counts",
                "Take the values of the specified edge-count formula over all admissible lists of part sizes.",
                AssessedProvenance.FromRepo()),
            Node("caroTuzaClaim", "Caro and Tuza, Section 6(1)",
                "For each r at least two and each n at or above the triangular threshold, the greatest edge count over graphs with path order at most r is proposed to equal the greatest benchmark count. Their notation is g for the graph extremum and f for the benchmark.",
                AssessedProvenance.FromLiterature(CaroTuza), ClaimBody(false)),
            Node("caroLauriZarbClaim", "Caro, Lauri, and Zarb, Section 5",
                "For each k at least three and each n at or above (k−1)(k+2)/2, the greatest edge count over connected graphs with path order less than k is proposed to equal the greatest benchmark count. Their notation is f for the graph extremum and g for the benchmark.",
                AssessedProvenance.FromLiterature(CaroLauriZarb), ClaimBody(true)),
            Node("claim", "The two universal assertions",
                "The disjunction holds if at least one of the two universal equalities holds.",
                AssessedProvenance.FromRepo(), Claims()),
            Node("part", "The eight parts",
                "Label the vertices from 0 to 48. Successive intervals of sizes 3, 4, 5, 6, 7, 7, 8 and 9 form the parts. The last three start at 25, 32 and 40 and are called A, B and C.",
                AssessedProvenance.FromRepo()),
            Node("deletedEdges", "The deleted matching",
                "With one-based subscripts inside each part, delete AᵢBᵢ for 1 ≤ i ≤ 3, Aᵢ₊₃Cᵢ for 1 ≤ i ≤ 4, and Bᵢ₊₃Cᵢ₊₄ for 1 ≤ i ≤ 5. Each vertex in A, B, or C appears once among the deleted endpoints.",
                AssessedProvenance.FromRepo()),
            Node("graph", "The connected graph on 49 vertices",
                "Keep the pairs in different parts other than the deleted matching. Each outside vertex has an edge to every first-part vertex, giving connectedness. The ambient degree of part j, with zero-based j, is 46−j. The degree sum 2048 gives 1024 edges. Every edge joins distinct degree classes, so a weakly monotone path visits at most eight vertices.",
                AssessedProvenance.FromRepo()),
            Node("result", "Both universal equalities fail",
                "At order 49 the thresholds are 36 for r=8 and 44 for k=9. The exact list recursion enumerates 89 strictly increasing positive eight-tuples of sum 49. Its induction uses the fact that the least remaining part size cannot exceed the average of the remaining entries. The minimum square sum is 359, attained by (2, 3, 4, 6, 7, 8, 9, 10). Both benchmark formulas have greatest value 1021. The connected witness has 1024 edges and is admissible for both graph maxima.",
                AssessedProvenance.FromRepo(CaroTuza, CaroLauriZarb), new Formula.Not(Par(Claims())), DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("caro-degree-monotone-extremal-equality"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Node(string name, string title, string prose,
        AssessedProvenance provenance, Formula? formula = null, DescribeRole role = DescribeRole.Definition,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("caro-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title),
            formula is null ? StatementSource.WithoutFormula() : StatementSource.FromAuthor(Disp(formula)),
            provenance, Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula Call(string symbol, params Formula[] args) =>
        new Formula.Apply(F.Id(symbol), [.. args]);
    private static Formula AtLeast(Formula lower, Formula upper) =>
        new Formula.Relation(lower, FormulaRelationOperator.LessThanOrEqual, upper);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula All(string v, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(v), N, body);

    private static Formula Claims() => new Formula.Logic(
        F.Id("caroTuzaClaim"), FormulaLogicOperator.Or, F.Id("caroLauriZarbClaim"));

    private static Formula ClaimBody(bool connected)
    {
        string parameter = connected ? "k" : "r";
        Formula p = F.Id(parameter), n = F.Id("n"), m = F.Id("m");
        Formula parts = connected ? Seq(p, Minus, D(1)) : p;
        Formula threshold = connected
            ? new Formula.Fraction(Seq(Par(parts), Par(Add(p, D(2)))), D(2))
            : Call("binom", Add(p, D(1)), D(2));
        Formula condition = F.Id(connected ? "Connected" : "TrueCondition");
        Formula score = connected ? F.Id("crossEdges") : Call("totalMinusWithin", n);
        Formula maxima = And(Call("IsGreatest", Call("graphEdgeCounts", n, parts, condition), m),
            Call("IsGreatest", Call("distinctPartEdgeCounts", n, parts, score), m));
        Formula common = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("m"), N, maxima);
        return All(parameter, All("n", Imp(AtLeast((connected ? D(3) : D(2)), p),
            Imp(AtLeast(threshold, n), common))));
    }
}
