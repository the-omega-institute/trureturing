using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class HurwitzObserverMomentDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/HurwitzObserverMoment";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Hurwitz reference lines give an entrywise formula for an observer-invariant rotation reading.",
        H("The Hurwitz sixth moment and the rotation permanent"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sixth-moment"),
                DeclarationHandle.Create(Module + ".sixthMoment_eq_permanent"),
                H("The Hurwitz sixth moment recovers the rotation permanent"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Even powers count the two signs of each reference line equally. Expanding the coordinate and half-unit contributions gives a homogeneous identity using the unnormalized rotation matrix."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("permanent-square"),
                DeclarationHandle.Create(Module + ".permanent_sq_eq_powerSums"),
                H("The permanent square is an entrywise moment expression"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The fourth and sixth entrywise power sums determine the permanent square after accounting for the squared quaternion norm."))),
                DescribeRole.Theorem))));
}
