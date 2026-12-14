using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion;

internal sealed class StrictReunionFrameGeometryDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two tangent rotations at a strict native reunion.",
        H("Tangent frames at a strict native reunion"),
        Blocks(Describe.Lean(
            DescribeId.Create("strict-native-reunion-tangent-frames"),
            DeclarationHandle.Create(
                "D5/S3/Geometry/UnitQuaternions/Holonomy/StrictReunion/FrameGeometry.strict_reunion_frames"),
            H("Angles, cube rotations and sharp tangent loss"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Take three unit native rotors with real part one half. Assume the direct and "
                    + "stitched gates agree at the signed endpoint and the three vertices are pairwise "
                    + "orthogonal. In the oriented tangent frame, round transport is a quarter-turn "
                    + "and the returned gate differential is a signed three-cycle.")),
                Paragraph(Text(
                    "The two rotations have angles π/2 and 2π/3. Their relative rotation has angle π. "
                    + "The axes have squared inner product 1/3, and the generated group consists of "
                    + "the 24 proper signed axis permutations. The sum of the two squared chords is "
                    + "at least one for every unit tangent, with a unit tangent attaining equality. "
                    + "In the adapted frame equality holds exactly when −x = s y and z = 2x, "
                    + "where s is the sign of the cycle.")),
                Paragraph(Text(
                    "The frame comes from the relative imaginary quaternions along the two "
                    + "outgoing arcs. The quaternion basis carries the exact reunited gate into "
                    + "this frame. The chord loss reduces to two squares in its coordinates. "
                    + "[Written calculation](https://github.com/the-omega-institute/trureturing-books/"
                    + "issues/6142#issuecomment-7432761916)."))),
            DescribeRole.Theorem))));
}
