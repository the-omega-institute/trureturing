using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class FourDeletionHomotopyDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/FourDeletionHomotopy.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The homotopy type of the four-deletion ladder complex conditional on its signed attachment classes.",
        H("The conditional four-deletion ladder homotopy type"),
        Blocks(
            Node("tree", "fourDeletionAuxiliaryTree", "Auxiliary spanning tree",
                "Connectivity of the auxiliary graph gives a spanning tree. Its tree triangles form a contractible subcomplex containing the full one-skeleton.",
                DescribeRole.Definition),
            Node("bands", "SignedAttachmentBandClasses", "Signed attachment classes",
                "In the ordered square charts the four bands of each tetrahedron correspond to deletion indices 2, 3, 0, 1. The required class for a surviving deletion is the corresponding sphere class with sign given by deletion parity. A deleted face in the core contributes the identity.",
                DescribeRole.Definition),
            Node("homotopy", "fourDeletionHomotopy_of_signedAttachmentBandClasses", "Conditional wedge decomposition",
                "Collapse the tree-triangle subcomplex. Use the original tetrahedron pushout, identifying each tetrahedron with the radial cone on its boundary. The four band classes give the signed projected boundary matrix. The two-sided integral changes of basis realize based wedge equivalences, and the diagonal reduced cone gives c two-spheres and beta plus c three-spheres. Here c is one on the bipartite seam and zero otherwise, and beta is the paper's count for cut size 2n minus 4.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string declaration, string title, string text,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create("four-deletion-homotopy-" + id),
            DeclarationHandle.Create(Owner + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))), role);
}
