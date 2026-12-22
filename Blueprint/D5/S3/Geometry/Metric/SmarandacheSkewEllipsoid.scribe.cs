using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Metric;

internal sealed class SmarandacheSkewEllipsoidDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Metric/SmarandacheSkewEllipsoid";
    private static readonly LibraryNoteRef Smarandache =
        LibraryNoteRef.Create("D5/L/Convexity/smarandache2010ninegeometry");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Interior of the strict skew secant-ratio locus for two ellipsoids.",
        H("Ratio points on skew ellipsoid secants"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("strict-skew-attainment"),
                DeclarationHandle.Create(Module + ".SkewAttainsAt"),
                H("Attainment on a skew secant"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Smarandache),
                Blocks(Paragraph(Text("For k > 0 take a common anchor A and points B₁ and B₂ on "
                    + "the respective ellipsoids. The three points are pairwise distinct and "
                    + "collinear. Their line is skew to the line through the centers c₁ and c₂. "
                    + "The ratio point is (B₁ + kB₂)/(1 + k)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("strict-skew-ellipsoid-interior"),
                DeclarationHandle.Create(Module + ".interior_nonempty_euclidean"),
                H("Nonempty interior for nonproportional ellipsoids"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Smarandache),
                Blocks(
                    Paragraph(Text("In real Euclidean three-space, suppose the two ellipsoids "
                        + "have distinct centers, positive definite nonproportional quadratic "
                        + "parts and a common point with independent normals. For every k > 0 "
                        + "the strict skew secant-ratio locus has nonempty ambient interior.")),
                    Paragraph(Text("A regular arc of common zeros contains a transverse point "
                        + "off the axis because the first quadratic restricts to a nonzero "
                        + "quadratic polynomial along the axis. At that anchor a linear form "
                        + "annihilates the plane spanned by the center displacement and the "
                        + "displacement to the anchor. It can be kept nonzero together with the "
                        + "strict secant factors and the tangent factor because they all "
                        + "restrict to polynomials on affine lines in direction space.")),
                    Paragraph(Text("The nonzero tangent factor gives a nonzero derivative of "
                        + "the residual along the common arc. The implicit function theorem "
                        + "then selects an anchor for each nearby ratio point. Linear independence "
                        + "of the axis direction, the displacement to the anchor and the secant "
                        + "displacement persists at the selected anchor and point."))),
                DescribeRole.Theorem))));
}
