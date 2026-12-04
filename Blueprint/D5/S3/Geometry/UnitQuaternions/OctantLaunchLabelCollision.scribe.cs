using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class OctantLaunchLabelCollisionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/OctantLaunchLabelCollision.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ternary launch comparison separates every eligible depth-three octant mirror pair.",
        H("The depth-three octant launch comparison"),
        Blocks(
            Paragraph(Text(
                "Take the vertex sum of each face in the frozen OctantEdgeSumFrame. "
                + "Each subdivision lists the three corner children followed by the central child. "
                + "The two intermediate pivots of a schedule are ordered from the first axis to the "
                + "second. The reflected reverse exchanges the first two coordinates of each pivot "
                + "and reverses their order.")),
            Describe.Lean(
                DescribeId.Create("octant-launch-label-collision"),
                DeclarationHandle.Create(Module + "claim"),
                H("An eligible mirror pair with equal launch comparisons"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "An eligible schedule has distinct projective pivots and a reflected reverse "
                    + "with a different first pivot ray. Projective equality is tested by the three "
                    + "coordinate cross products. The equality of the outer legs is tested by "
                    + "cross multiplying the squared normalized dot products with the endpoint axes. "
                    + "The claim asks whether some eligible schedule has the same comparison of "
                    + "the third and second launch coordinates as its reflected reverse."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octant-launch-label-collision-refutation"),
                DeclarationHandle.Create(Module + "result"),
                H("The ternary comparison distinguishes every eligible mirror pair"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Lean reduces the finite search for a collision to false. The original "
                        + "comparison uses the third and second coordinates of the first pivot. "
                        + "The comparison after reflection and reversal therefore uses the third "
                        + "and first coordinates of the last pivot.")),
                    Paragraph(Text(
                        "The scope is the integer equal-outer-leg catalogue of reflected reverses. "
                        + "The source question and the book calculation are at "
                        + "https://github.com/the-omega-institute/trureturing/issues/39532 and "
                        + "https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7400389230."))),
                DescribeRole.Theorem))));
}
