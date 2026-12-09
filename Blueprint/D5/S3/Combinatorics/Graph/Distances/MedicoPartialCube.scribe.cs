using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class MedicoPartialCubeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Distances/MedicoPartialCube";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/hellmuth2023medico");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every finite connected simple graph with a medico vertex and no induced K₂,₃ embeds isometrically in a finite Boolean hypercube.",
        H("Medico vertices and isometric hypercube embeddings"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("exists-isometric-hypercube-embedding-of-medico"),
                DeclarationHandle.Create(Module + ".exists_isometric_hypercube_embedding_of_medico"),
                H("Isometric hypercube embedding from a medico vertex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Let V be a finite vertex type and G a connected simple graph on V. "
                        + "Suppose μ is a medico vertex of G, so each pairwise distinct triple "
                        + "μ, x, y has a unique vertex in all three pairwise shortest-path intervals. "
                        + "Suppose G has no induced copy of the complete bipartite graph K₂,₃. "
                        + "There is a natural number n and an injective map encode from V to "
                        + "Fin n → Bool. For every x and y in V, "
                        + "(hypercube n).dist (encode x) (encode y) = G.dist x y.")),
                    Paragraph(Text(
                        "This gives the isometric embedding asked for in Problem 2 of Section 4 "
                        + "of arXiv:2304.06453v1 for finite connected graphs. A k-median graph "
                        + "with k ≥ 1 supplies a medico vertex. Theorem 1.3 of Yan, Xie, Huang "
                        + "and Xu (arXiv:2612.06800v1) gives an isomorphism to the entire cube "
                        + "Qᵣ for finite r-regular induced-K₂,₃-free k-median graphs.")),
                    Paragraph(Text(
                        "Give μ the empty label and insert vertices in nondecreasing distance "
                        + "from μ. Maintain finite set labels whose symmetric-difference "
                        + "cardinalities equal graph distances on the labeled prefix. For every "
                        + "old vertex x, including one at the same rank as the new vertex v, "
                        + "the median of μ, v and x gives a shortest route from v to x starting "
                        + "with a predecessor of v, a neighbor one layer closer to μ. "
                        + "The triangle inequality bounds every predecessor route below by "
                        + "the graph distance.")),
                    Paragraph(Text(
                        "For a unique predecessor, add to its label a coordinate absent from "
                        + "all old labels. For two or more predecessors, take the union U of the "
                        + "labels of two distinct predecessors. Their rooted median has the "
                        + "intersection label and lies two layers below v. A third predecessor "
                        + "whose label contains the intersection would give three pairwise "
                        + "nonadjacent common neighbors of v and that median, inducing K₂,₃. "
                        + "The equal label sizes and the pairwise distance of two then force "
                        + "each predecessor label to be U with one coordinate deleted.")),
                    Paragraph(Text(
                        "Assign U to v. For an old label X, the route through a predecessor "
                        + "has length equal to the size of the symmetric difference of X and U, "
                        + "with an extra two exactly when X contains that predecessor's deleted "
                        + "coordinate. If X contained every deleted coordinate, every predecessor "
                        + "route would be shortest and x would differ from μ, whose label is empty. "
                        + "The rooted median of x with each of two distinct predecessors would "
                        + "then also be a median of μ, x and v. Their labels are the intersections "
                        + "of X with the respective predecessor labels "
                        + "and differ because the deleted coordinates are distinct and present "
                        + "in X. This contradicts uniqueness, so some route attains the required "
                        + "distance and the prefix invariant extends.")),
                    Paragraph(Text(
                        "Enumerate the finite union of all labels and take their Boolean "
                        + "membership indicators. Cube graph distance is Hamming distance, "
                        + "which counts the symmetric difference of the labels. Connectedness "
                        + "makes graph distance zero only for equal vertices, giving injectivity."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hellmuth-2023-problem-2-isometric-hypercube"),
                    ResolutionKind.Proved))),
        []));
}
