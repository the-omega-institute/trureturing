using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class SikoraAlonTarsiExtremalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiExtremal.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Algebra/sikora2026alon");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For each n ≥ 1, the balanced complete bipartite graph attains the maximum Alon–Tarsi join threshold.",
        H("Sikora's Question 9.3"),
        Blocks(
            Paragraph(Text(
                "Question 9.3 asks whether the balanced complete bipartite graph attains F(n), " +
                "the maximum of the join threshold over n-vertex graphs. The source considers finite, " +
                "simple, nonempty graphs and allows disconnected graphs. " +
                "<https://arxiv.org/html/2611.37757v1#S9.Thmtheorem3>")),
            Paragraph(Text(
                "For n = 1, the balanced construction has parts of sizes zero and one. " +
                "Every one-vertex graph is edgeless and already has chromatic and " +
                "Alon–Tarsi numbers both equal to one, so the maximum join threshold " +
                "is zero and is attained by that construction.")),
            Describe.Lean(DescribeId.Create("sikora-question-9-3"),
                DeclarationHandle.Create(Prefix + "sikora_question_9_3"),
                H("The exact maximum and balanced attainment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For every n ≥ 1, each simple graph on any finite vertex type of cardinality n " +
                        "has a least successful clique size k at most floor((n − 2)²/8). The complete " +
                        "bipartite graph with parts of sizes floor(n/2) and ceil(n/2) has exactly n " +
                        "vertices and its least successful clique size equals " +
                        "floor((n − 2)²/8). At n = 1, one part is empty and the threshold is zero.")),
                    Paragraph(Text(
                        "The join adds k pairwise adjacent vertices, each adjacent to every original " +
                        "vertex. Success is the equality of its Alon–Tarsi number with χ(G) + k. " +
                        "The Alon–Tarsi number is the least d admitting a nonzero coefficient of the " +
                        "integer graph polynomial with every exponent below d. The product uses one " +
                        "oriented difference per edge, and the choice of orientation changes only the " +
                        "overall sign. Since the chromatic number of the join is χ(G) + k and bounds " +
                        "its Alon–Tarsi number from below, success is equivalent to a nonzero " +
                        "coefficient with every exponent at most χ(G) + k − 1.")),
                    Paragraph(Text(
                        "For a complete multipartite graph with q nonempty parts of sizes mᵢ, the " +
                        "finite-grid proof transfers bounded coefficient existence in both directions " +
                        "at cap q − 1. The collapsed pair exponent is (mᵢ − 1)(mⱼ − 1) + 1. " +
                        "Monomial padding reduces the two coefficient tests to uniform exponent q − 1, " +
                        "with total-degree bounds given by q − 1 times the respective variable counts. " +
                        "Proper vertex assignments on q rational nodes are constant on parts and " +
                        "bijective from parts to nodes. Cancelling the Lagrange denominators identifies " +
                        "the padded coefficient sums up to a nonzero sign.")),
                    Paragraph(Text(
                        "For an optimal r-colouring set aᵢ = mᵢ − 1. The collapsed polynomial divides " +
                        "the square of the edge polynomial with pair multiplicities " +
                        "1 + floor(aᵢaⱼ/2). The square has a nonzero coefficient at the incident " +
                        "degree vector by reflection of complementary exponents. Its divisor therefore " +
                        "has a nonzero coefficient with exponent at class i at most r − 1 plus the " +
                        "sum of floor(aᵢaⱼ/2) over j distinct from i. For r ≥ 2, the sum is at most " +
                        "floor((n − r)²/8), using the bound aᵢ(n − r − aᵢ) ≤ (n − r)²/4. " +
                        "Take k = floor((n − 2)²/8). The k singleton classes extend the coefficient " +
                        "with exponents r through r + k − 1. The multipartite coefficient then " +
                        "transfers to the join of G by spanning-subgraph divisibility. " +
                        "For r = 1, the edgeless graph succeeds at k = 0.")),
                    Paragraph(Text(
                        "For n ≥ 2, the two original parts of the balanced graph give a single pair factor " +
                        "of degree μ = (floor(n/2) − 1)(ceil(n/2) − 1) + 1 in the collapse " +
                        "after joining. The join cap is k + 1. If k < floor((n − 2)²/8), then " +
                        "μ > 2(k + 1), so this factor forces an exponent above the cap. " +
                        "The reverse finite-grid transfer excludes success for these k. " +
                        "The general upper bound gives attainment at the stated value."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("sikora-2026-alon-tarsi-extremal"),
                    ResolutionKind.Proved)))));
}
