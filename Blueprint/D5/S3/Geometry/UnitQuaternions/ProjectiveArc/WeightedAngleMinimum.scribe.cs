using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ProjectiveArc;

internal sealed class WeightedAngleMinimumDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Geometry/UnitQuaternions/ProjectiveArc/WeightedAngleMinimum";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two positive sine-square terms have a unique minimizing split on a strictly acute segment.",
        H("The weighted angle split"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("acute-weighted-angle-minimum"),
                DeclarationHandle.Create(Module + ".weighted_angle_minimum"),
                H("The unique split"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let h,k > 0 and 0 < L < π/2. On 0 ≤ s ≤ L, minimize "
                    + "h sin² s + k sin²(L − s). Put Q = √((h + k)² − 4hk sin² L). "
                    + "The unique minimizer is s₀ = (L + arcsin((k − h) sin L / Q))/2 and lies in (0,L). "
                    + "Its cost is C(h,k;L) = (h + k − Q)/2. The doubled-angle expression is "
                    + "(h + k − Q cos(2(s − s₀)))/2, giving strict inequality at every other split."))),
                DescribeRole.Theorem))));
}
