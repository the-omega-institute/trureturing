using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Kneser;

internal sealed class FaultVisibilityOuterDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityOuter.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/cicerone2026faultvisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The high-fault outer maximum in the two-element Kneser graph is the larger of the star and join sizes, with two five-clique exceptions.",
        H("The high-fault outer visibility maximum"),
        Blocks(
            Describe.Lean(DescribeId.Create("kneser-fault-visibility-outer-exact"),
                DeclarationHandle.Create(Prefix + "outer_source_exact"),
                H("Exact outer maximum on the original Kneser graph"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For natural numbers n and r with 7≤n and 2r+3≤n, take k=(n−3 choose 2)−1−r. Among finite sets satisfying the outer shortest-path condition on K(n,2), the greatest cardinality is 10 at (n,r)=(9,3) or (10,3), and max(n−1,2r+3) at every other point in the stated range.")),
                    Paragraph(Text("A selected pair e activates every triple formed by adding one ground point to it. Counting degrees outside e bounds the number of selected disjoint pairs. At the two boundary orders, a residual matching or the single degree-two configuration would violate a further active-triple inequality in a sufficiently large family. Counting against two disjoint selected pairs then bounds the size, and equality at the boundary forces a complete graph on five ground points.")),
                    Paragraph(Text("A full star attains n−1. The join of one edge with r+1 independent ground points attains 2r+3. A five-clique with the remaining ground points isolated attains 10 at the exceptional orders. The path-to-triple equivalence identifies these bounds with the maximum for Definition 2.2(ii) in the selected outer branch of Problem 1."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cicerone-2026-kneser-high-fault-outer"),
                    ResolutionKind.Proved)))));
}
