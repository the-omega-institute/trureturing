using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Gluing;

internal sealed class ReducedMappingConeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Gluing/ReducedMappingCone.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        DefinitionDsl.GeneralHeader(
            "D5/S3/Geometry/Gluing/ReducedMappingCone",
            "The reduced mapping cone of an ordinary wedge uses one cylinder on the entire wedge.",
            "reduced-mapping-cone",
            [Anchor.ParseCanonical("mathlib/module/Mathlib.Topology.CompactOpen")]),
        H("The reduced mapping cone on a wedge"),
        Blocks(
            Node("reduced-cylinder", "ReducedCylinder", "The reduced cylinder quotient",
                "Attach the height-one end of the cylinder by the given map. Identify the height-zero end and the interval over the marked point with the image of that point."),
            Node("target-inclusion", "target", "The target inclusion",
                "Include the target as the first summand before taking the quotient."),
            Node("cylinder-inclusion", "cylinder", "The cylinder representatives",
                "Include the points of the cylinder as the second summand before taking the quotient."),
            Node("source-strong-deformation-equivalence", "sourceStrongDeformationEquivalence", "Strong deformation retract of the source",
                "The inclusion of the retract induces a map of reduced cones over the target. At deformation time s, divide the cylinder at height 1 − s/2. Below that height, rescale to the whole cylinder and apply the source deformation at time s. Above it, follow the attaching map applied to the source deformation at time 2(1 − t), where t is cylinder height. The formulas agree along the cut. At time one this motion factors through the smaller cone. On the smaller cone the corresponding homotopy only reschedules cylinder height. Both inverse homotopies fix the target pointwise."),
            Node("attaching-homotopy-equivalence", "attachingHomotopyEquivalence", "Point-fixed homotopy of attaching maps",
                "Collapse the marked interval in the cylinder on the source. The attaching homotopy descends to this quotient, since it keeps the marked point fixed. Both ends are strong deformation retracts by sliding the interval coordinate toward the chosen end. Their reduced cones therefore compare by based equivalences with the cone of the descended homotopy."),
            Node("source-homotopy-equivalence", "sourceHomotopyEquivalence", "Based homotopy equivalence of the source",
                "A based source endomorphism homotopic to the identity induces a cone equivalence. Its homotopy descends through the reduced cylinder on the source, and the induced map from the cone over that cylinder is a strict left inverse to the inclusion at the identity end. For a based homotopy equivalence and its inverse, the cone maps of both composites are of this form. Their based inverses supply the inverse homotopies for the cone map induced by the source equivalence. The comparison for homotopic attaching maps then gives the result for a triangle that commutes up to point-fixed homotopy."),
            Node("target-map", "targetMap", "Postcomposition on the target",
                "Apply the target map on the target summand and keep the cylinder representatives at their original heights."),
            Node("target-homotopy-equivalence", "targetHomotopyEquivalence", "Based homotopy equivalence of the target",
                "For a point-fixed homotopy from the identity of the target to an endomorphism, move the target by the homotopy while shrinking the collar that compares the attaching maps. At the last time the collar disappears and the map is the strict postcomposition map. For a target equivalence with a based inverse, apply this construction to both sequential composites. Their based homotopy inverses give two point-fixed inverse homotopies for the strict cone map."),
            Node("radial-attachment-target", "radialAttachmentTarget", "The target in the ordinary radial attachment",
                "The target maps into the pushout that attaches the original coned cells."),
            Node("radial-reduced-target", "radialReducedTarget", "The target in the radial quotient",
                "Follow the target map into the attachment by the quotient that collapses the marked spokes."),
            Node("radial-path", "radialPath", "The radial cylinder representatives",
                "Apply the marked ordinary cone chart in each summand and then take its image in the spoke quotient."),
            Node("radial-reduced-cone-homeomorphism", "radialReducedConeHomeomorph", "One cylinder on the entire wedge",
                "Each cone chart gives a map from a radial cell into the cylinder quotient. These maps agree with the target inclusion on the attaching boundaries and are constant on the spokes. In reverse, the paths in the radial cells agree on the marked points. They descend through the wedge as a map into the compact-open space of paths, giving a jointly continuous cylinder map. The two quotient maps are inverse and identify the target and cylinder representatives pointwise. The construction includes the empty wedge."),
            Node("radial-attachment-equivalence", "radialAttachmentEquivalence", "Based equivalence from the ordinary attachment",
                "Compose the spoke collapse with the cylinder homeomorphism. The inverse uses the inverse homeomorphism and the inverse to the spoke collapse. Transport the two point-fixed inverse homotopies along the homeomorphism. The forward map identifies the copies of the original target pointwise."))));

    private static DocumentBlock Node(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
