using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ProjectiveArc;

internal sealed class PositiveWeightComparisonDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Geometry/UnitQuaternions/ProjectiveArc/PositiveWeightComparison";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An ordered pin-arc competitor bounds the five-face action.",
        H("Projective pin-arc comparison"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-projective-pin-arc-comparison"),
                DeclarationHandle.Create(Module + ".action_pinArc_comparison"),
                H("An ordered competitor"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For unit vectors use the projective angle arccos |⟨p,q⟩| and defect sin² of that angle. "
                    + "Take orthonormal e,f and let q(t) = cos(t)e + sin(t)f with endpoints q(0), q(δ), "
                    + "where 0 ≤ δ ≤ π/2. For d equal to the separation of v and w, the competitor has "
                    + "0 ≤ t_v ≤ t_u ≤ t_w ≤ δ and t_w − t_v = min(d,δ). Its cost is no larger than the original "
                    + "cost when the four comparison weights are positive and the middle weight is nonnegative. "
                    + "The comparison is strict if d > δ, if angle(A,v) + d + angle(w,B) > δ, or if angle(v,u) + angle(u,w) > d."))),
                DescribeRole.Theorem))));
}
