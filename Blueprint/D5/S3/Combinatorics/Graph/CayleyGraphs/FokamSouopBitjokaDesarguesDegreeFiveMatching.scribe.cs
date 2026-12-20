using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs;

internal sealed class FokamSouopBitjokaDesarguesDegreeFiveMatchingDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesarguesDegreeFiveMatching.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/fokamsouopbitjoka2026deficiency");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A permutation bound and a structural classification for induced Desargues matchings.",
        H("Compatible matchings on the Desargues graph"),
        Blocks(
            Describe.Lean(DescribeId.Create("desargues-matching-bound"),
                DeclarationHandle.Create(Prefix + "matching_card_le_six"), H("At most six matching edges"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Each edge joins disjoint two-subsets on the two Kneser sheets. "
                        + "For a compatible set of edges, neither crossed pair from two distinct edges is "
                        + "disjoint. Such a set has at most six edges.")),
                    Paragraph(Text("An edge assigns an event of twenty among the 120 permutations of the five "
                        + "points by requiring both left points to precede both right points. Two distinct "
                        + "compatible edges have a point in each crossed intersection. A permutation in "
                        + "both events would order these two points in both directions. Disjointness of "
                        + "the events gives twenty times the number of edges at most 120.")),
                    Paragraph(Text("He, Theorem 2, Section 3.1 (DOI 10.5281/zenodo.24765786), obtains the same "
                        + "upper bound on full fibers from quotient incidences. The permutation bound here "
                        + "applies to any compatible Desargues matching."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("desargues-five-edge-classification"),
                DeclarationHandle.Create(Prefix + "matching_type_of_five"),
                H("Common-neighbor counts for five matching edges"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a compatible five-edge matching, sum the common-neighbor counts "
                        + "of the two left endpoints and of the two right endpoints for each pair of "
                        + "distinct edges. Either every sum is one, or all sums are even and one edge "
                        + "has sum two with each of the other four.")),
                    Paragraph(Text("The five left endpoints are distinct. Regard the remaining five "
                        + "two-subsets as edges of a graph on the five points. For each present left pair, "
                        + "the unique point omitted by its matching edge is a common neighbor in this "
                        + "missing-pair graph, by compatibility. The missing-pair graph has five edges "
                        + "and every nonedge has a common neighbor. A leaf forces its neighbor to be "
                        + "adjacent to all four other vertices, giving a triangle with two leaves at "
                        + "one vertex. With no leaves, the degree sum forces degree two at every vertex, "
                        + "giving a five-cycle.")),
                    Paragraph(Text("Relabeling preserves adjacency and the two sheet counts. In each "
                        + "normal form, the proof checks pairs of eligible edges using the constraint "
                        + "on the omitted point. The left pair formed by the two leaves occurs in "
                        + "the matching and furnishes the distinguished edge in the even case. He also "
                        + "uses the two five-edge shapes, expressed through the graph of selected left pairs."))),
                DescribeRole.Theorem))));
}
