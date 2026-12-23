using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Gluing;

internal sealed class DiagonalReducedMappingConeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        DefinitionDsl.GeneralHeader(
            "D5/S3/Geometry/Gluing/DiagonalReducedMappingCone",
            "The reduced cone of an identity and zero block splits as a wedge of cube spheres.",
            "reduced-mapping-cone",
            [Anchor.ParseCanonical("mathlib/module/Mathlib.Topology.CompactOpen")]),
        H("The reduced cone of a diagonal attaching map"),
        Blocks(
            Node("cube-sphere-three", "CubeSphereThree", "The cube three-sphere",
                "Collapse the entire boundary of the three-cube to one point."),
            Node("cube-sphere-three-base", "cubeSphereThreeBase", "The cube basepoint",
                "Use the boundary class, represented by the vertex with all coordinates zero."),
            Node("mixed-sphere-wedge", "MixedSphereWedge", "A wedge of cube spheres",
                "Take one square boundary quotient per cokernel index and one three-cube boundary quotient per kernel index."),
            Node("mixed-sphere-wedge-base", "mixedSphereWedgeBase", "The common wedge point",
                "Use the shared boundary class of the sphere summands. The distinguished point also defines the basepoint of the empty wedge."),
            Node("block-attaching", "blockAttaching", "The block attaching map",
                "Send each identity summand to the matching target summand by the identity. Send each kernel summand to the target basepoint."),
            Node("block-cone-equivalence", "blockConeEquivalence", "The reduced cone of the block map",
                "Contract each identity cylinder and the corresponding target summand by multiplying height by one minus the homotopy time. The remaining target spheres stay fixed. Each kernel cylinder collapses its two end faces and the cylinder over the square boundary, giving the three-cube boundary quotient. The comparison maps are inverse on the mixed wedge and the contraction gives the other point-fixed inverse homotopy."),
            Node("block-matrix", "blockMatrix", "The rectangular identity block",
                "The matching row of an identity column has entry one. Every other entry is zero."),
            Node("block-matrix-cone-equivalence", "blockMatrixConeEquivalence", "The matrix realization of the block",
                "The class of a matrix column is the corresponding summand class for an identity column and the trivial class for a kernel column. The point-fixed homotopies of the square quotients glue on the source wedge. Attaching homotopy invariance then compares the resulting cones."))));

    private static DocumentBlock Node(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
