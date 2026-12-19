using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Gluing;

internal sealed class FiniteRadialAttachmentDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Gluing/FiniteRadialAttachment.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        DefinitionDsl.GeneralHeader(
            "D5/S3/Geometry/Gluing/FiniteRadialAttachment",
            "Marked radial attachments of finite simplicial boundaries.",
            "finite-radial-attachment",
            [Anchor.ParseCanonical("mathlib/module/Mathlib.Topology.Category.TopCat.Limits.Basic")]),
        H("Marked radial attachments"),
        Blocks(
            Node("radial-cone-chart", "markedRadialConeHomeomorph", "The marked ordinary cone chart",
                "A boundary vertex supplies a point of the finite boundary realization. The barycentric join chart identifies the height-zero quotient with the coned cell, sends height one to the original boundary, and carries the marked radial interval onto the apex-to-vertex edge."),
            Node("radial-boundary-projection", "radialBoundaryProjection", "Projection onto the original boundary",
                "Forget the zero apex coordinate on the coned cell's boundary to recover the original realization."),
            Node("radial-reduced-cone", "RadialReducedCone", "The reduced coned-cell model",
                "Restrict the continuous wedge map to each boundary and attach its coned cell. Collapse the common basepoint together with the marked radial interval of each cell."),
            Node("radial-spoke-collapse", "radialSpokeCollapse", "Reduced cone comparison for a wedge",
                "For every family of finite boundary complexes with a marked vertex in each, the canonical reduction is a based equivalence. The finite relative cylinder proof applies to the concrete spoke edges and includes the empty wedge."))));

    private static DocumentBlock Node(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
