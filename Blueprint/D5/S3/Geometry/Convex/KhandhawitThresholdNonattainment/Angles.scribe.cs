using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment;

internal sealed class AnglesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Angles";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/khandhawit2026minimumareaconvexhulls");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The balance and crossing equations constrain the angles, and the threshold equation has a witness in a strict interval.",
        H("Angle bounds and threshold existence"),
        Blocks(
            Describe.Lean(DescribeId.Create("khandhawit-angle-bounds"),
                DeclarationHandle.Create(Module + ".angle_facts_of_balance_crossing"),
                H("Bounds from the balance and crossing equations"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Suppose 0 < a < 1, 0 < θ < π/6, and 0 < φ < π/2. "
                    + "If θ satisfies the balance equation (37) and φ satisfies the crossing equation "
                    + "2 sin φ = cos(π/6 − (φ − θ)), then 0 < θ < π/12, θ < φ < π/6, and tan φ > 1/2."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("khandhawit-threshold-exists"),
                DeclarationHandle.Create(Module + ".threshold_exists"),
                H("Existence of an admissible threshold triple"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("There are a, θ, and φ with 15/32 < a < 1/2, 0 < θ < π/6, "
                    + "and θ < φ < π/6 that satisfy (37), the crossing of (41) and (42), and (44). "
                    + "Equation (44) equates the weighted rectangle expression to cos(π/6 − θ)/4. "
                    + "Along the balance and crossing angles, the difference of these two expressions "
                    + "is continuous and has opposite signs at the endpoints."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("khandhawit-threshold-parameter-bounds"),
                DeclarationHandle.Create(Module + ".threshold_parameter_bounds"),
                H("Strict bounds for every admissible threshold parameter"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Assume 1/3 ≤ a < 1, 0 < θ < π/6, and θ < φ < π/6, "
                    + "with the balance, crossing, and threshold equations satisfied. Then 15/32 < a < 1/2. "
                    + "The threshold difference is strictly increasing on the admissible parameter interval, "
                    + "so this parameter agrees with the existence witness."))),
                DescribeRole.Theorem))));
}
