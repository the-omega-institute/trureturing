using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment;

internal sealed class PlacementDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Placement";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rectangle coordinates preserve area, and fixed-segment isometries transfer the four angle lifts.",
        H("Placement in rectangle coordinates"),
        Blocks(
            Describe.Lean(DescribeId.Create("khandhawit-placement-representative"),
                DeclarationHandle.Create(Module + ".representative_supplier"),
                H("Geometric data in rectangle coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonnegative side lengths a and b and arbitrary triangle and rectangle "
                    + "translations, rotate the hull through −φ, where φ is the rectangle angle. In real "
                    + "product coordinates the image is compact and convex with the original Lebesgue area. "
                    + "It contains (0, 0), (cos φ, −sin φ), the transformed equilateral triangle of side 1/2 "
                    + "with first edge directed at θ − φ, and the axis-aligned a by b box at the transformed "
                    + "rectangle base point."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("khandhawit-placement-physical-lifts"),
                DeclarationHandle.Create(Module + ".physical_lifts"),
                H("Area-preserving transfer of the four physical lifts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Suppose the rectangle and triangle angles are one of (φ, θ), "
                    + "(φ, θ + π/3), (π − φ, π/3 − θ), and (π − φ, 2π/3 − θ). For every placement at "
                    + "that pair there is a placement at (φ, θ) with the same hull area. A measure-preserving "
                    + "affine isometry carries the representative hull onto the given hull and preserves "
                    + "the fixed unit segment as a set."))),
                DescribeRole.Theorem))));
}
