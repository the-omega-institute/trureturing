using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment;

internal sealed class SecondPairDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/SecondPair";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/khandhawit2026minimumareaconvexhulls");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The area equality at the second threshold pair is incompatible with the normalized containment conditions.",
        H("Area contradiction at the normalized second pair"),
        Blocks(Describe.Lean(DescribeId.Create("khandhawit-second-pair-area-contradiction"),
            DeclarationHandle.Create(Module + ".integrated_height_hull_contradiction"),
            H("Incompatible height and supporting contacts"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text("Assume 15/32 < a < 1/2, 0 < θ < π/12, θ < φ < π/6, and tan φ > 1/2, "
                + "with the balance and crossing equations. Put b = (1 − a)/2. Let K be compact and convex "
                + "and contain (0, 0), (cos φ, −sin φ), a side-1/2 equilateral triangle with first edge "
                + "directed at θ − φ in counterclockwise order, and an axis-aligned a by b rectangle. "
                + "If a sin φ + b cos φ = cos(π/6 − θ)/2, "
                + "then the area of K cannot equal (a sin φ + b cos φ)/2.")),
                Paragraph(Text("The two equalities would determine K from the segment endpoints and two "
                    + "triangle vertices and force rectangle contacts on its supporting lines. Those contacts "
                    + "require a rectangle height strictly greater than b."))),
            DescribeRole.Theorem))));
}
