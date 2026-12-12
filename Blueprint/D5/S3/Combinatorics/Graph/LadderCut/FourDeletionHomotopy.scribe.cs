using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class FourDeletionHomotopyDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/FourDeletionHomotopy.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The homotopy type of the cut complex at cut size 2n minus 4 for both physical ladder seams.",
        H("The four-deletion ladder homotopy type"),
        Blocks(
            Describe.Lean(DescribeId.Create("four-deletion-homotopy-homotopy"),
                DeclarationHandle.Create(Owner + "fourDeletionHomotopy"), H("Wedge decomposition"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every n at least five, the physical ladder cut complex at cut size 2n minus 4 is homotopy equivalent to a wedge of c two-spheres and k three-spheres. The count c is one for the circular ladder at even n and the Möbius ladder at odd n, and zero in the other cases. The three-sphere count k is the paper's beta for this cut size plus c.")),
                    Paragraph(Text("A spanning tree of the auxiliary graph gives a contractible tree-triangle subcomplex containing the full one-skeleton. Collapse this subcomplex and identify each original tetrahedron with the radial cone on its boundary. The whole attaching loop has the alternating product of the four ordered face classes. In the triangle wedge charts a surviving face supplies its own sphere class and a collapsed face supplies the identity, giving the signed projected boundary matrix.")),
                    Paragraph(Text("The two integral changes of basis are realized by based wedge equivalences. In the reduced cone of the resulting block map, the identity block collapses, the unused target spheres remain two-spheres, and the unused source spheres suspend to three-spheres."))),
                DescribeRole.Theorem))));
}
