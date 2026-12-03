using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Eulerian;

internal sealed class InwardArborescenceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Eulerian/InwardArborescence";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A principal out-Laplacian cofactor counts spanning in-arborescences.",
        H("The single-root directed matrix-tree formula"),
        Blocks(Describe.Lean(
            DescribeId.Create("inward-arborescence-cofactor"),
            DeclarationHandle.Create(Module + ".inward_card_fin"),
            H("Rooted trees from a principal cofactor"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Combinatorics/zernik2013allminors")),
            Blocks(
                Paragraph(Text(
                    "Let E be a decidable arc relation on Fin N and let r be a vertex. "
                    + "Let L be a rational matrix with zero column sums, whose off-diagonal entry "
                    + "at (i,j) is −1 when j points to i and 0 otherwise. The determinant obtained "
                    + "by deleting row and column r equals the number of spanning in-arborescences "
                    + "of E rooted at r. In the tree carrier the parent precedes the child, "
                    + "so the directed arc goes from the second coordinate to the first.")),
                Paragraph(Text(
                    "Apply the all-minors formula to −L with both root sets equal to {r}. "
                    + "The matching on one root has sign one and the cofactor sign cancels "
                    + "the determinant sign from −L. The weight of a rooted forest is one "
                    + "exactly when every edge follows the arcs of E. Filtering the forest sum "
                    + "by that condition gives the cardinality of the inward trees."))),
            DescribeRole.Theorem))));
}
