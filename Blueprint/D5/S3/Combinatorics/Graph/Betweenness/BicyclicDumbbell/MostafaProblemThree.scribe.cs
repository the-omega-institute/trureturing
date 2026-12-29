using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell;

internal sealed class MostafaProblemThreeDocument : IScribeDocumentDefinition
{
    private const string Result =
        "D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree.mostafa_problem_3";
    private const string Slug = "mostafa-2026-bicyclic-dumbbell";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp Goodman–Kruskal bound and unique attaining graph in Mostafa's Problem 3.",
        H("The triangle dumbbell minimizes bicyclic Goodman–Kruskal gamma"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mostafa-problem-three"),
                DeclarationHandle.Create(Result),
                H("Sharp bound and equality at every order from ten"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "Fix an order n of at least ten. The canonical graph on Fin n is the path "
                        + "on n vertices with chords closing its first and last triples into triangles. "
                        + "The two disjoint triangles are joined at their junctions by a path of n minus "
                        + "five edges. The canonical graph is connected, has n plus one edges, and has "
                        + "Goodman–Kruskal gamma equal to (10 minus n) divided by (n minus 2).")),
                    Paragraph(Text(
                        "Every connected simple graph of order n with n plus one edges has gamma at "
                        + "least this value. Equality holds exactly when the graph is isomorphic to "
                        + "the canonical triangle dumbbell. The bound is strict whenever there is a "
                        + "degree-one vertex. The gamma denominator is positive for the "
                        + "canonical graph and for every graph being compared.")),
                    Paragraph(Text(
                        "Betweenness is the unnormalized sum of fractions of shortest paths through "
                        + "the scored vertex over unordered pairs of distinct endpoints outside that "
                        + "vertex. Gamma divides the difference of the concordant and discordant counts "
                        + "by their sum. Ties in either coordinate contribute to neither count. The "
                        + "linear order on the finite vertex type selects one representative for each "
                        + "unordered comparison pair.")),
                    Paragraph(Text(
                        "The comparison reduces to asking whether (n minus six) times the concordant "
                        + "count is at least four times the discordant count, with strictness and "
                        + "equality preserved. For graphs with leaves, zero scores at leaves and "
                        + "positive scores at vertices of degree at least three give pair-count bounds. "
                        + "The refined discordance bound handles order sixteen, and the degree and "
                        + "score counts handle every larger order. For orders ten through fifteen "
                        + "the proof reduces the cases left by the bounds to subdivision codes. "
                        + "The checked cover and exact shortest-path counts give strictness on "
                        + "2,454 residual representatives and transfer it by graph isomorphism.")),
                    Paragraph(Text(
                        "In the leafless case the total degree excess above two is two. With one degree-four vertex "
                        + "the graph consists of two cycles meeting at that vertex and gamma is one. "
                        + "With two degree-three vertices the classification gives a theta graph or "
                        + "two disjoint cycles joined by a path. The theta case is strict. In the "
                        + "joined-cycle case the comparison is exact at two triangles, and the "
                        + "path length is fixed by the order."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create(Slug), ResolutionKind.Proved)))));
}
