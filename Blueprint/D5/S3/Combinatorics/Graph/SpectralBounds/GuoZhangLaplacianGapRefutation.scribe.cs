using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpectralBounds;

internal sealed class GuoZhangLaplacianGapRefutationDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Combinatorics/Graph/SpectralBounds/GuoZhangLaplacianGapRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/guozhang2025projectiveplanes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A connected balanced bipartite graph exceeds the order-five projective plane's "
        + "unnormalized Laplacian gap at the same vertex, edge and side counts.",
        H("Guo–Zhang Question 2 on the unnormalized Laplacian gap"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("guo-zhang-laplacian-gap-claim"),
                DeclarationHandle.Create(Owner + "claim"),
                H("The matched-count extremality claim"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Question 2 in arXiv:2509.06247v2, §4, p. 19 asks whether finite "
                        + "projective planes are extremal for the spectral gap from the average "
                        + "of eigenvalues of the unnormalized graph Laplacian. Here the "
                        + "Laplacian is the real degree matrix minus the real adjacency matrix. "
                        + "The center is the trace divided by the vertex count, or twice the "
                        + "edge count divided by the vertex count. The gap is the attained "
                        + "minimum absolute distance to this center over the real spectrum.")),
                    Paragraph(Text(
                        "The Lean claim compares each finite projective plane incidence graph "
                        + "with every finite simple graph at the same vertex and edge counts, "
                        + "requiring both graphs to be connected and to admit balanced "
                        + "bipartitions with one side as large as the plane's point set. "
                        + "The unrestricted affirmative comparison would imply this claim."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("guo-zhang-laplacian-gap-refutation"),
                DeclarationHandle.Create(Owner + "result"),
                H("An order-five counterexample"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Every projective plane of order five gives a connected incidence graph "
                        + "with 31 vertices on each side and 186 edges. Its mean eigenvalue is 6. "
                        + "If B is the point-line incidence matrix, both Gram matrices have "
                        + "the form 5I plus the all-ones matrix. The block eigenvector equations "
                        + "give the lower bound √5 on distance to 6. A difference of two point "
                        + "coordinates yields an eigenvector attaining the bound after supplying "
                        + "its line component. A cyclic difference set on 31 labels certifies "
                        + "existence of an order-five plane.")),
                    Paragraph(Text(
                        "The competitor has a complete bipartite core with six vertices on each "
                        + "side. Each of the 25 additional vertices on a side has three consecutive "
                        + "neighbors in the opposite core, wrapping modulo six. The graph is "
                        + "connected and balanced bipartite, with 62 vertices, 186 edges, and "
                        + "mean eigenvalue 6. Its peripheral block is 3I and the core block "
                        + "is bounded below by 12I. The block eigenvector equations exclude "
                        + "all real eigenvalues in the open interval (3,12). Two peripheral "
                        + "vertices with the same neighbors supply the eigenvalue 3 by taking "
                        + "the difference of their coordinate vectors. Its exact gap is 3, "
                        + "which exceeds √5.")),
                    Paragraph(Text(
                        "Theorem 1's regular-class conclusion still holds by shifting the "
                        + "adjacency matrix by the common degree. Formalizing the proposed "
                        + "uniform family for orders at least five begins with uniform counts "
                        + "for the cyclic attachments."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("guo-zhang-2025-question-2-laplacian-gap"),
                    ResolutionKind.Refuted))), []));
}
