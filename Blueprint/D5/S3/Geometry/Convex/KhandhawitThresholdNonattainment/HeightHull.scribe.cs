using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment;

internal sealed class HeightHullDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/HeightHull";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equality in the normalized height bound determines the hull from four points.",
        H("Hull rigidity from height equality"),
        Blocks(Describe.Lean(DescribeId.Create("khandhawit-height-hull-equality"),
            DeclarationHandle.Create(Module + ".normalized_height_hull_eq"),
            H("Hull of the segment endpoints and two triangle vertices"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Assume 15/32 < a < 1/2 and 0 < θ < π/12, and put b = (1 − a)/2. "
                + "A compact convex set K contains (0, 0), (cos φ, −sin φ), a translated axis-aligned "
                + "a by b rectangle, and the side-1/2 equilateral triangle labeled T₁, T₂, T₃ "
                + "counterclockwise, with T₁T₂ directed at θ − φ. If the area of K equals "
                + "(a sin φ + b cos φ)/2 and a sin φ + b cos φ = cos(π/6 − θ)/2, "
                + "then K is exactly the convex hull of the two segment endpoints, T₁, and T₃."))),
            DescribeRole.Theorem))));
}
