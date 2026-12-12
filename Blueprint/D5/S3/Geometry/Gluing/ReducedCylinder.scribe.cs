using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Gluing;

internal sealed class ReducedCylinderDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Gluing/ReducedCylinder.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        DefinitionDsl.GeneralHeader(
            "D5/S3/Geometry/Gluing/ReducedCylinder",
            "Point-fixed source and target equivalences preserve the reduced cylinder.",
            "reduced-mapping-cone",
            [Anchor.ParseCanonical("mathlib/module/Mathlib.Topology.CompactOpen")]),
        H("Homotopy invariance of the reduced cylinder"),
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
                "For a point-fixed homotopy from the identity of the target to an endomorphism, move the target by the homotopy while shrinking the collar that compares the attaching maps. At the last time the collar disappears and the map is the strict postcomposition map. For a target equivalence with a based inverse, apply this construction to both sequential composites. Their based homotopy inverses give two point-fixed inverse homotopies for the strict cone map."))));

    private static DocumentBlock Node(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
