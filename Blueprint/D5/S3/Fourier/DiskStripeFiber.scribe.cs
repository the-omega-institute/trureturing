using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Fourier;

internal sealed class DiskStripeFiberDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Fourier/DiskStripeFiber.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact open disk stripe fibers and their finite lag matrices.",
        H("Finite Disk Stripe Fibers"),
        Blocks(
            Paragraph(Text(
                "A radius-b disk in frequency space is sliced at height v along the lattice u + 4j. "
                + "This finite model supplies the geometry and matrix entries for the stripe "
                + "decomposition. The Fourier convergence, measurable unitary, operator spectra "
                + "and annulus transfer belong to the wider request. "
                + "Sources are https://github.com/the-omega-institute/trureturing-books/issues/10521#issuecomment-7721848807 "
                + "and https://github.com/the-omega-institute/trureturing-requests/issues/2119 .")),
            Result("disk-stripe-membership", "mem_fiber_iff", "Exact disk membership",
                "The finite index set is Ico with lower endpoint floor((-r-u)/4) + 1 and exclusive "
                + "upper endpoint ceil((r-u)/4), where r is the square root of b² - v². "
                + "Its integer members satisfy (u + 4j)² + v² < b²."),
            Result("disk-stripe-exterior", "fiber_eq_empty_of_height", "Exterior heights",
                "The strict fiber is empty whenever b² - v² is nonpositive, including equality."),
            Result("disk-stripe-consecutive", "mem_fiber_of_between", "Consecutive indices",
                "Every integer between two members of the fiber belongs to the same fiber."),
            Result("disk-stripe-cardinality", "card_fiber_le", "Sharp cardinality bound",
                "For positive b, the cardinality is at most ceil(b/2). The separation of the "
                + "extreme points of a nonempty fiber is strictly below the disk diameter. "
                + "At b = 2m the open boundary thus excludes size m + 1."),
            Result("disk-stripe-rectangle", "exists_rectangle_fiber_eq", "Interior rectangles",
                "Every positive admissible size occurs on a nonempty open rectangle in "
                + "(0,4) × (-b,b). A parity-dependent centered block is shifted by a small positive "
                + "offset. Strict inclusion of its endpoints and strict exclusion of the two "
                + "nearest exterior indices persist on a rectangle by continuity."),
            Result("disk-stripe-reindex", "reindex_fiberMatrix", "Ordered lag matrix",
                "Under increasing Fin enumeration, index i is the lower endpoint plus i. "
                + "Reindexing the actual fiber matrix therefore gives entries c(i-k) for any "
                + "integer lag function c, including on the empty fiber."),
            Result("disk-stripe-small-rows", "stripe_rows", "The first two stripe matrices",
                "Using the algebraic stripe coefficient formula, the size-one matrix has entry "
                + "zero. The size-two matrix has zero diagonal and both off-diagonal entries "
                + "equal to sin(πτ)/π."))));

    private static DocumentBlock.Describe Result(string id, string declaration, string title, string description) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(description))), DescribeRole.Theorem);
}
