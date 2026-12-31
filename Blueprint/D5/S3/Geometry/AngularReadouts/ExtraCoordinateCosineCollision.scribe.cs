using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class ExtraCoordinateCosineCollisionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In four real dimensions at threshold one eighth, the coordinate and signed pair probes with one arbitrary extra query still admit two distinct projective pairs with equal total gate values.",
        H("A two-pair collision after one extra coordinate query"),
        Blocks(
            Describe.Lean(DescribeId.Create("extra-coordinate-cosine-collision"),
                DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/ExtraCoordinateCosineCollision.extra_query_collides"),
                H("One extra query cannot resolve the coordinate probes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take the four coordinate axes and both signed probes for each of the six coordinate pairs. For every nonzero real vector chosen as one additional query, there are two unordered pairs of directions with identical sums of their clipped squared-cosine gates at all these queries, at threshold one eighth. Their four directions are pairwise distinct and have integer representatives of coordinate magnitude at most four.")),
                    Paragraph(Text("Each of three constructions rotates two disjointly supported equal-length integer vectors with two opposite rotation choices. On a signed coordinate probe, the two coefficients seen by the rotations either have equal magnitude or one is zero. Thus the squared projections agree as pairs across the two rotation choices, even after clipping.")),
                    Paragraph(Text("For the extra vector, signed permutations put its normalized coordinates in nonnegative decreasing order. Two linear tests put all four projections in the active range for one of the constructions. When both tests fail, their combined bound and the unit-length identity force all four projections of the remaining construction into the inactive range. Signed permutations preserve the coordinate probe directions and the integer bounds."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Geometry/AngularReadouts/FixedQueryCosineCollision")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Geometry/AngularReadouts/ProjectiveCosineGates"))
        ]));
}
