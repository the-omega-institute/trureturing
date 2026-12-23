using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Kneser;

internal sealed class FaultVisibilitySmallFaultDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Kneser/FaultVisibilitySmallFault.";
    private const string Range = "For natural k and n with k + 9 ≤ n and n ≤ 2k + 5, ";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/cicerone2026faultvisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Range + "the greatest attainable mutual and outer fault-visibility cardinalities in K(n, 2) are both (n choose 2) − k − 7.",
        H("Kneser visibility below the order cutoff"),
        Blocks(
            Paragraph(Text("The interval is part of Problem 1 in Cicerone (arXiv:2612.20000v1). The order bounds imply k ≥ 4. The result includes the earlier range k ≥ 60 and covers k from 4 through 59 under the same order bounds. At k = 4 and n = 13 both maxima are 67.")),
            Paragraph(Text("The vertices of K(n, 2) are ground pairs, adjacent when disjoint. Distinct nonadjacent vertices have a ground triple as their union. Their original shortest paths have length two, and each omitted pair disjoint from the triple supplies one possible internal vertex. Thus a triple subject to the visibility condition needs at least k + 1 disjoint omissions.")),
            Describe.Lean(DescribeId.Create("kneser-small-fault-mutual-exact"),
                DeclarationHandle.Create(Prefix + "mutual_small_fault_exact"),
                H("Exact mutual maximum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(Range + "the greatest attainable cardinality under MutualShortest is (n choose 2) − k − 7. Definition 2.1 applies to distinct nonadjacent pairs with both endpoints selected, so a triple needs the disjoint omissions when it contains at least two selected pairs.")),
                    Paragraph(Text("Thin a putative larger mutual selection to k + 6 omitted pairs. Its omitted graph has m = k + 6 ≥ 10 edges, m + 3 ≤ n, and n + 7 ≤ 2m. Under these conditions the graph contains a triple spanning at most one edge and meeting at least six. That triple contains at least two selected pairs and at most k disjoint omissions.")),
                    Paragraph(Text("To find the triple, assume that each triple spanning at most one edge meets at most five. Two nonneighbors of a vertex give a degree cap of five. A common nonneighbor of any two vertices bounds their degree sum by five plus their adjacency indicator. Degrees four and five contradict m ≥ 10. Adjacent degree-three vertices would confine all positive-degree vertices to at most six ground points. For a degree-three vertex with a degree-two nonneighbor, the total degree is at most fifteen. If it has no such nonneighbor, the total degree is at most n + 5. With degree at most two, the excess forces at least seven degree-two vertices, which contain an independent triple.")),
                    Paragraph(Text("Omit the k + 7 consecutive edges of a path on k + 8 ground vertices. Every triple meets at most six omitted edges since the path has maximum degree two. At least k + 1 disjoint omissions remain for every triple, yielding attainment."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cicerone-2026-kneser-small-fault-mutual"),
                    ResolutionKind.Proved)),
            Describe.Lean(DescribeId.Create("kneser-small-fault-outer-exact"),
                DeclarationHandle.Create(Prefix + "outer_small_fault_exact"),
                H("Exact outer maximum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(Range + "the greatest attainable cardinality under OuterShortest is (n choose 2) − k − 7. Definition 2.2(ii) applies to distinct nonadjacent pairs with at least one selected endpoint, so every triple containing a selected pair needs at least k + 1 disjoint omissions.")),
                    Paragraph(Text("Every mutual constraint also applies under the outer rule, giving the same upper bound. The path construction leaves at least k + 1 disjoint omissions for every triple, including all triples subject to the outer rule."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cicerone-2026-kneser-small-fault-outer"),
                    ResolutionKind.Proved))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Graph/Kneser/FaultVisibility")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityFour"))
        ]));
}
