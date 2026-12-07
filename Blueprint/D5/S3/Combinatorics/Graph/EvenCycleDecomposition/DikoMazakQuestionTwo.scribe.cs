using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EvenCycleDecomposition;

internal sealed class DikoMazakQuestionTwoDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.";
    private const string Question =
        "Does there exist a simple 4- or 6-regular graph admitting an ecd whose ecd index is at least 4 or 5, respectively?";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/diko2026even");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A connected simple six-regular graph on 138 vertices has even cycle decomposition index five.",
        H("The degree-six arm of Diko–Mazák Question 2"),
        Blocks(
            Paragraph(Text("Alex Diko and Ján Mazák ask “" + Question
                + "” Their introduction fixes connected graphs. The degree-six arm asks for a connected simple six-regular graph that admits an even cycle decomposition and requires at least five colors. "
                + "[arXiv v1, §4, Question 2](https://arxiv.org/html/2611.41240v1#Thmconjecture2)")),
            Theorem("witness-connected", "graph_connected", "Connectivity of the witness",
                "Each nonzero vertex has an adjacent parent with a smaller rank in the spanning tree certificate. Induction on that rank gives a walk from zero to every vertex."),
            Theorem("witness-degree", "graph_neighborFinset_card", "Six neighbors at every vertex",
                "The normalized graph edges incident with a vertex correspond bijectively to its neighbors. The degree check counts six such edges at each vertex."),
            Theorem("upper-decomposition-checks", "upper_decomposition_of_checks", "Interpreting the finite checks",
                "Successful shape checks turn each row into a simple even cyclic word. Exact list permutation and the absence of duplicate graph edges give coverage and edge disjointness. The color check gives vertex disjointness within each color."),
            Theorem("five-color-family", "upperFamily_isDecomposition", "A five-color even cycle decomposition",
                "The explicit certificate gives an exact partition into 60 cycles using five colors. Six are lifted base cycles of lengths 6, 18, 16, 14, 12 and 24. Each of the 18 gadgets contributes three further six-cycles."),
            Theorem("four-color-obstruction", "no_four_color_decomposition", "Four colors are impossible",
                "Suppose there is an even cycle decomposition with palette Fin 4. The two attachments of each gadget have the same color, and the retained edge has a different color by cut parity and the degree bound in each color. Summing the two colors in the two-dimensional vector space over the field with two elements gives a nonzero label on each base edge. The three labels at each base vertex are distinct, which gives a proper three-edge coloring of the expanded Petersen graph."),
            Theorem("palette-threshold", "has_decomposition_iff", "Exactly the palettes of size at least five",
                "Any decomposition with at most four colors embeds into a four-color palette. The explicit five-color decomposition embeds into every palette of size at least five."),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Owner + "result"),
                H("A connected witness of exact index five"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The theorem exhibits an edge set of strictly increasing endpoint pairs and a simple graph on Fin 138 with decidable adjacency. Adjacency is membership of the normalized pair in that edge set. The graph is connected and every vertex has six neighbors. The same edge set admits a five-color even cycle decomposition and excludes every four-color one."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("diko-mazak-2026-question-2-six-regular"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Theorem(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
