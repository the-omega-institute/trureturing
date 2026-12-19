using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Convex;

internal sealed class RationalSimplexImageDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Convex/RationalSimplexImage";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rational simplex fibers have finite rational image hulls and rational image preimages.",
        H("Linear images of rational simplex fibers"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("simplex-image-eq-convex-hull-rat-cast"),
                DeclarationHandle.Create(Module + ".image_eq_convexHull_ratCast"),
                H("The finite rational image hull"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For rational matrices A and B and rational right-hand side b on finite index sets, "
                    + "the real B-image of the fiber of Ax = b in the standard simplex is the real "
                    + "convex hull of the coordinatewise casts of finitely many rational vectors. "
                    + "A simplex point has nonnegative coordinates summing to one. On the support "
                    + "of each extreme point the equations have a unique solution, giving finitely "
                    + "many rational extreme points whose images generate the hull."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rat-cast-mem-real-simplex-image"),
                DeclarationHandle.Create(Module + ".ratCast_mem_realImage_iff"),
                H("A rational preimage for every rational image point"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A rational vector z has its real cast in the real B-image of the fiber if and "
                    + "only if z is the B-image of a rational point of the fiber. Append the target "
                    + "equations Bx = z to Ax = b. A nonempty real simplex fiber for these rational "
                    + "equations has a rational extreme point. The converse is coordinatewise casting."))),
                DescribeRole.Theorem))));
}
