using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Metric;

internal sealed class SmarandacheMixedMidpointRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Metric/SmarandacheMixedMidpointRefutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/smarandache2010ninegeometry");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "No nonzero real polynomial of degree at most two vanishes on this strict mixed midpoint locus.",
        H("A strict mixed midpoint locus in real three-space"),
        Blocks(
            Paragraph(Text("Smarandache's Open Problem 9.3 asks what happens when two ellipsoids or a sphere "
                + "and an ellipsoid replace the two spheres in the ratio-division construction. The scope here "
                + "is quadratic containment for one mixed pair at the origin and ratio k = 1. "
                + "Smarandache, arXiv:1003.2153v4, PDF page 11. https://arxiv.org/pdf/1003.2153v4#page=11")),
            Definition("InLocus", "Strict midpoint locus",
                "The origin belongs to the unit sphere centered at (1,0,0) and to the ellipsoid "
                + "2x² + (y − 3/2)² + z² = 9/4. Choose one line through the origin and an endpoint on "
                + "each surface. Both endpoints differ from the origin and from each other. Take their midpoint."),
            Definition("evalQuadratic", "Real polynomial evaluation",
                "The coefficients multiply 1, x, y, z, x², y², z², xy, xz and yz, in that order."),
            Definition("claim", "Quadratic containment",
                "Some real coefficient vector has at least one nonzero entry and evaluates to zero "
                + "at every member of the strict locus."),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Module + ".result"),
                H("No containing quadric"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a direction (x,y,z), the respective second parameters on the line "
                        + "are 2x/(x² + y² + z²) and 3y/(2x² + y² + z²). Ten rational directions give "
                        + "nonzero and unequal parameters. Their midpoints give ten linear equations in "
                        + "the coefficients, whose only real solution is zero. The direction (1,−1,0) "
                        + "gives the origin itself as a midpoint of two distinct nonzero endpoints. "
                        + "https://github.com/the-omega-institute/trureturing/issues/46439")),
                    Paragraph(Text("The z = 0 restriction is the mixed planar example in unsolved-science "
                        + "#623. The six-coefficient planar certificate in #3757 leaves the spatial "
                        + "monomials untested. The classification of arbitrary pairs and ratios in 9.3 "
                        + "remains open in this development. https://github.com/Okidoki9903/unsolved-science/pull/623 "
                        + "https://github.com/Okidoki9903/unsolved-science/pull/3757"))),
                DescribeRole.Theorem))));

    private static DocumentBlock Definition(string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create(name.ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
