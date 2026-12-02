using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class FreudenthalTorusWindingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/FreudenthalTorusWinding";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Short winding loops in the Freudenthal torus",
        H("Short winding loops in the Freudenthal torus"),
        Blocks(Describe.Lean(
            DescribeId.Create("freudenthal-torus-short-winding-dichotomy"),
            DeclarationHandle.Create($"{Module}.oldEdgeWindingDichotomy"),
            H("Every old-edge selection has a short winding witness"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "The triangulation has fifteen vertices and six staircase tetrahedra at each cyclic translation. "
                + "The chosen edges contain a winding triangle or quadrilateral, or a pentagon whose first "
                + "winding coordinate has magnitude at least four. Otherwise there are four unchosen edges "
                + "whose consecutive pairs share tetrahedra and whose first endpoints trace a winding walk."))),
            DescribeRole.Theorem))));
}
