using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class MedicoConvexSubgraphDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/hellmuthmedico2023");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every nonempty geodesically convex subgraph of a connected graph with a medico vertex has a medico vertex.",
        H("Medico vertices in nonempty convex subgraphs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("between"),
                DeclarationHandle.Create(Module + ".Between"),
                H("Shortest-path interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "A vertex z lies between a and b when the sum of the distances "
                    + "from a to z and from z to b equals the distance from a to b. "
                    + "In a connected graph this equality means that z lies on a shortest "
                    + "path from a to b. Mathlib's natural-number graph distance is zero "
                    + "for unreachable pairs."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("median"),
                DeclarationHandle.Create(Module + ".Median"),
                H("Median"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "A median belongs to all three pairwise shortest-path intervals "
                    + "of the given vertices."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("medico"),
                DeclarationHandle.Create(Module + ".Medico"),
                H("Medico vertex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For every pair x and y such that a, x and y are pairwise distinct, "
                    + "there exists exactly one median of a, x and y."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("geodesically-convex"),
                DeclarationHandle.Create(Module + ".GeodesicallyConvex"),
                H("Geodesically convex subgraph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Every shortest ambient walk between vertices of the subgraph has "
                    + "all its vertices and edges in that subgraph."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("convex-subgraph-has-medico"),
                DeclarationHandle.Create(Module + ".convex_subgraph_has_medico"),
                H("Medico inheritance for nonempty convex subgraphs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "This answers Problem 3 of Section 5.1 of arXiv:2304.06453v1 "
                        + "for nonempty convex subgraphs. In a connected ambient graph "
                        + "with a medico vertex, each such subgraph is connected and "
                        + "has a medico vertex in its own graph metric. "
                        + "The carrier can be arbitrary, including the finite graphs in the problem.")),
                    Paragraph(Text(
                        "Convexity places every shortest ambient walk in the subgraph, "
                        + "so those walks lift to walks of equal length on the subtype. "
                        + "Mapping subgraph walks back to the ambient graph proves equality "
                        + "of the two distances. Concatenating shortest walks through an "
                        + "interval vertex proves interval closure of the vertex set.")),
                    Paragraph(Text(
                        "Choose a subgraph vertex v minimizing the natural distance to "
                        + "the ambient medico mu. Such a minimum exists by nonemptiness. "
                        + "For any subgraph vertex x distinct from v and mu, the ambient "
                        + "median of mu, v and x lies in the subgraph by interval closure. "
                        + "Since this median lies between mu and v, minimality forces it "
                        + "to equal v. Thus v lies between mu and every subgraph vertex, "
                        + "including the coincident cases.")),
                    Paragraph(Text(
                        "If mu belongs to the subgraph, minimality gives mu = v. "
                        + "For a distinct triple formed by v, x and y in the subgraph, "
                        + "mu, x and y are therefore also pairwise distinct. Their unique "
                        + "ambient median belongs to the subgraph. Subtracting the common "
                        + "distance from mu to v in the interval equalities identifies "
                        + "the ambient medians with those for v, x and y inside the subgraph. "
                        + "Distance equality transports existence and uniqueness to the "
                        + "subgraph metric."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hellmuth-2023-problem-3-convex-subgraph-medico"),
                    ResolutionKind.Proved))),
        []));
}
