using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class FourDeletionHomotopyDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/FourDeletionHomotopy.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/agarwalbasakdubeyghosh2026laddercuts");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The homotopy type of the cut complex at cut size 2n minus 4 for both physical ladder seams.",
        H("The four-deletion ladder homotopy type"),
        Blocks(
            Describe.Lean(DescribeId.Create("four-deletion-homotopy-homotopy"),
                DeclarationHandle.Create(Owner + "fourDeletionHomotopy"), H("Wedge decomposition"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every non-bipartite circular or Möbius ladder with n at least five, "
                        + "the cut complex at cut size 2n minus 4 is homotopy equivalent to a wedge of beta "
                        + "three-spheres. For every bipartite ladder in the same range, it is homotopy equivalent "
                        + "to a wedge of one two-sphere and beta plus one three-spheres. The bipartite case occurs "
                        + "at even n for the circular ladder and odd n for the Möbius ladder. These are the two "
                        + "four-deletion clauses of [Question 9.2](https://arxiv.org/html/2612.16996v1#S9.Thmtheorem2).")),
                    Paragraph(Text("Here beta is evaluated on the given ladder at cut size 2n minus 4. For a graph "
                        + "on N vertices and cut size k, it is the binomial coefficient with upper index N minus one "
                        + "and lower index k minus one, minus the number of k-element subsets inducing connected "
                        + "subgraphs, plus the number of (k plus one)-element subsets inducing 2-connected "
                        + "subgraphs. [Equation (1.1)](https://arxiv.org/html/2612.16996v1#S1.E1)")),
                    Paragraph(Text("A spanning tree of the auxiliary graph gives a contractible tree-triangle subcomplex containing the full one-skeleton. Collapse this subcomplex and identify each original tetrahedron with the radial cone on its boundary. The whole attaching loop has the alternating product of the four ordered face classes. In the triangle wedge charts a surviving face supplies its own sphere class and a collapsed face supplies the identity, giving the signed projected boundary matrix.")),
                    Paragraph(Text("The two integral changes of basis are realized by based wedge equivalences. In the reduced cone of the resulting block map, the identity block collapses, the unused target spheres remain two-spheres, and the unused source spheres suspend to three-spheres."))),
                DescribeRole.Theorem))));
}
