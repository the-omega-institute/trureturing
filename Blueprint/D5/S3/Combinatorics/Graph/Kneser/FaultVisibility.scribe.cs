using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Kneser;

internal sealed class FaultVisibilityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Kneser/FaultVisibility.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/cicerone2026faultvisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Shortest paths in the two-element Kneser graph correspond to pairs outside active triples.",
        H("Fault-tolerant visibility in the two-element Kneser graph"),
        Blocks(
            DescribeItem("ShortestClear", "Internally disjoint shortest paths", DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source),
                "For two distinct nonadjacent Kneser vertices a and b, k-clear means that k+1 shortest paths in the original graph join a to b. Their internal vertices are outside the selected family and no internal vertex lies on two paths."),
            DescribeItem("TripleFeasible", "The active-triple condition", DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source),
                "If a triple contains at least the specified number of selected pairs, at most r selected pairs are wholly outside the triple."),
            DescribeItem("outer_shortest_bridge", "Outer visibility uses triples containing one selected pair",
                DescribeRole.Theorem, AssessedProvenance.FromLiterature(Source),
                "For n at least 5 and k+1+r equal to the binomial coefficient (n−3 choose 2), the outer shortest-path condition is equivalent to triple feasibility with threshold 1. The union of two distinct nonadjacent endpoint pairs is a triple. Every available middle vertex is a pair in its complement outside the selected family. Each triple containing a selected pair is the union of such endpoints."),
            DescribeItem("mutual_shortest_bridge", "Mutual visibility uses triples containing two selected pairs",
                DescribeRole.Theorem, AssessedProvenance.FromLiterature(Source),
                "Under the same hypotheses, the mutual shortest-path condition is equivalent to triple feasibility with threshold 2. Two distinct selected pairs in a triple supply the endpoints, and each middle vertex in its complement supplies a length-two geodesic."),
            DescribeItem("high_fault_parameters", "The high-fault parameters lie in Problem 1",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                "If n is at least 7 and 2r+3 is at most n, set B to (n−3 choose 2) and k to B−1−r. Then k+1+r=B, 1≤k, n≤2k+5 and k<B."))));

    private static DocumentBlock DescribeItem(string name, string title, DescribeRole role,
        AssessedProvenance provenance, string prose) =>
        Describe.Lean(DescribeId.Create("kneser-fault-visibility-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            provenance, Blocks(Paragraph(Text(prose))), role);
}
