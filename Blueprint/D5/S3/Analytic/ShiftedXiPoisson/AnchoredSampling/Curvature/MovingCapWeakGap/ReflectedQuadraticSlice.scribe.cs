using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ReflectedQuadraticSliceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Width of reflected quadratic angular slices",
        H("Disagreement of two strict sublevel tests"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("reflected-quadratic-slice-bounds"),
                DeclarationHandle.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ReflectedQuadraticSlice.reflected_quadratic_slice_bounds"),
                H("Linear upper and lower slice-width bounds"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Compare the tests db²±2tb√(1−t²b²)c<a in the open chart |tb|<1. "
                        + "For d>0 and t≥0, the length where exactly one test holds is at most 8|c|t/d. "
                        + "The upper estimate includes slices with a tangency or no real root.")),
                    Paragraph(Text(
                          "For c≠0 and t>0, suppose a positive root b₀ satisfies db₀²=a. "
                        + "If |c|t/(10d)≤b₀/2 and 3tb₀/2≤1/2, an interval around b₀ supplies "
                        + "the lower bound |c|t/(5d). The odd term strictly dominates "
                        + "the displacement of the even quadratic on that interval."))),
                DescribeRole.Theorem)),
        []));
}
