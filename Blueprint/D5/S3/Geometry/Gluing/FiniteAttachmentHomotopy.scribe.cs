using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Gluing;

internal sealed class FiniteAttachmentHomotopyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        DefinitionDsl.GeneralHeader(
            "D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy",
            "Homotopy invariance of attachments via the two ends of a cylinder pushout.",
            "finite-attachment-homotopy",
            [Anchor.ParseCanonical("mathlib/module/Mathlib.Topology.Category.TopCat.Limits.Basic")]),
        H("Homotopy invariance of attachments"),
        Blocks(
            Node("attachment", "Attachment", "The topological attachment",
                "The attachment is the TopCat pushout of the attaching map and the boundary inclusion."),
            Paragraph(Text("An attaching homotopy gives a common pushout with a cylinder on each cell. Each endpoint pushout maps into it by inclusion. In the reverse direction evaluate the extended attaching homotopy on the bottom-or-side retract. The endpoint composite is the identity. For the other composite, apply the retraction at height st, then add the remaining height (1-s)t and truncate at one. This fixes the side throughout. Currying into the compact-open space of interval maps gives a jointly continuous deformation by the pushout universal property.")),
            Node("simplicial-inclusion", "simplicialInclusion", "The coproduct of simplicial inclusions",
                "Each boundary point is included with its original realization coordinates and cell index."),
            Node("simplicial-attachment", "simplicialAttachCongr", "Attachments along finite simplicial pairs",
                "Use the original coordinate retraction and homotopy extension from FiniteSubcomplexCylinder on each pair, then compose the two endpoint equivalences."),
            Node("spoke-collapse", "simplicialSpokeCollapse", "Based collapse of marked spokes",
                "In each finite cell a convex spoke subcomplex meets the attaching boundary at its marked point, and all marked points have the same attaching image. Straight-line contraction on the spoke and the identity on the boundary paste and extend by the finite cylinder homotopy extension theorem. The resulting deformation descends through the attachment and carries the spoke set into itself at every time. Its endpoint supplies an inverse to the quotient, with both homotopies fixing the respective basepoints."),
            Node("radial-cone-chart", "markedRadialConeHomeomorph", "The marked ordinary cone chart",
                "A boundary vertex supplies a point of the finite boundary realization. The barycentric join chart identifies the height-zero quotient with the coned cell, sends height one to the original boundary, and carries the marked radial interval onto the apex-to-vertex edge."),
            Node("radial-reduced-cone", "RadialReducedCone", "The reduced coned-cell model",
                "Restrict the continuous wedge map to each boundary and attach its coned cell. Collapse the common basepoint together with the marked radial interval of each cell."),
            Node("radial-spoke-collapse", "radialSpokeCollapse", "Reduced cone comparison for a wedge",
                "For every family of finite boundary complexes with a marked vertex in each, the canonical reduction is a based equivalence. The finite relative cylinder proof applies to the concrete spoke edges and includes the empty wedge."),
            Node("disk-inclusion", "diskInclusion", "The coproduct of disk boundaries",
                "Each summand uses Mathlib's TopCat disk-boundary inclusion."),
            Node("disk-attachment", "diskAttachCongr", "Attachments of ordinary disks",
                "Project each disk cylinder radially away from the point at height two over its centre. The larger of the spatial norm and one minus half the height determines the denominator. The map lands on the bottom or side and fixes both pieces. The same endpoint construction then applies in every dimension, including dimension three."))));

    private static DocumentBlock Node(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
