using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class BeatonCameronDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every connected finite triangle-free simple graph G, let P be the path on the same number of vertices and K the balanced complete bipartite graph. The evaluation of P is at least that of G from the greatest real root of G through zero. The evaluation of G is at least that of K from the greatest real root of K through zero. Both intervals include their endpoints.",
        H("The Beaton–Cameron independence order"),
        Blocks(Describe.Lean(
            DescribeId.Create("beaton-cameron"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Polynomials/BeatonCameron.beaton_cameron"),
            H("The Beaton–Cameron independence order"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(
                "D5/L/TriangleFreeGraphs/beatoncameron2022largestindependenceroot")),
            Blocks(Paragraph(Text("For every connected finite triangle-free simple graph G, let P be the path on the same number of vertices and K the balanced complete bipartite graph. The evaluation of P is at least that of G from the greatest real root of G through zero. The evaluation of G is at least that of K from the greatest real root of K through zero. Both intervals include their endpoints.")),
                Paragraph(Text("The lower comparison composes the rooted terminal-leaf move to a path with the spanning-tree comparison. The upper comparison combines induced deletion, twin-class symmetrization and bipartition balancing."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("beaton-cameron-2022-triangle-free-independence-order"),
                ResolutionKind.Proved))),
        []));
}
