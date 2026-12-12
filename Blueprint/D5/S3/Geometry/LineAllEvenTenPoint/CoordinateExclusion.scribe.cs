using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.LineAllEvenTenPoint;

internal sealed class CoordinateExclusionDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/kalmanovichnivasch2026linealleven");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "No ten-point line-all-even set spans real three-space",
        H("The ten-point line-all-even exclusion"), Blocks(
            Describe.Lean(DescribeId.Create("ten-point-exclusion"),
                DeclarationHandle.Create(
                    "D5/S3/Geometry/LineAllEvenTenPoint/CoordinateExclusion.no_spanning_tenPoint_lineAllEven_fin3"),
                H("A spanning ten-point set has an odd direction"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Let S be a finite set of ten distinct points of real three-space with full affine span. "
                        + "For a nonzero vector d, the image of S modulo the real span of d counts precisely the "
                        + "parallel lines in direction d that meet S. For at least one direction this count is odd.")),
                    Paragraph(Text(
                        "The proof transports S by a linear equivalence to a product model. A direction with a "
                        + "three-point fiber yields an eight-point planar projection with a marked point. "
                        + "If the mark is in the last four ranks, negating the first coordinate reverses the ranks "
                        + "and moves the mark into the first four. The quotient and lift conditions place the "
                        + "resulting planar sweep in a filtered exact search. Its mark and schedule select "
                        + "one of 1476 checked determinant systems. The lifted geometry "
                        + "supplies the zero and strictly positive rows, including the marked midpoint constraint "
                        + "where required. The certificate cancels their weighted sum, giving a contradiction.")))),
            Paragraph(Text(
                "Problem 5.1 asks for the exact minimum. The exclusion and the paper's cardinality parity "
                + "observation together give a lower bound of twelve. The forty-point construction is the "
                + "upper bound reported by the paper.")))));
}
