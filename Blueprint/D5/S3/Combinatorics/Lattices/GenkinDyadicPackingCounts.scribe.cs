using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Lattices;

internal sealed class GenkinDyadicPackingCountsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/genkin2026unique");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Counts of repeated labels and parity words control the finite packing error.",
        H("Counting bounds for Genkin’s dyadic packings"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("repeated-label-count"),
                DeclarationHandle.Create(Owner + "card_repeatedLabels_le"),
                H("Bound on repeated labels"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Cross-label differences have one-sided unit bounds. Each repeated fiber "
                    + "supplies opposite gaps, and the two coordinates of a gap witness "
                    + "give an injective record of the repeated label."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("count-from-labels-and-fibers"),
                DeclarationHandle.Create(Owner + "card_le_image_add_mul_repeatedLabels"),
                H("Total count from labeled fibers"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Count one point per attained label. Each repeated fiber of size at most cap "
                    + "then contributes at most cap minus one additional points."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("two-center-binary-count"),
                DeclarationHandle.Create(Owner + "card_binary_image_le_of_two_centers"),
                H("Binary labels near two centers"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "On the selected coordinates where the centers differ, two unit-distance "
                    + "constraints force the midpoint. Both exception budgets count only coordinates "
                    + "in that set. The budgets add, and coordinates outside the set can contribute "
                    + "arbitrary bits."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("parity-equality"),
                DeclarationHandle.Create(Owner + "parity_eq_iff"),
                H("Equality of parity labels"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Two lattice vectors have the same binary parity label exactly when "
                    + "their residues modulo two agree at every coordinate."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("secondary-parity-fiber-count"),
                DeclarationHandle.Create(Owner + "card_secondary_fiber_le"),
                H("Bound on one secondary parity fiber"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Fix a secondary parity label. If the affine half-scale points in that fiber "
                    + "differ from the fixed center by vectors in the one-sided difference set, "
                    + "a stars-and-bars argument bounds the fiber by twice the binomial count "
                    + "choosing ⌊n/4⌋ from n + ⌊n/4⌋."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binary-ball-count"),
                DeclarationHandle.Create(Owner + "card_binary_ball"),
                H("Number of words near a binary center"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "In a binary ball each word is determined by its set of changed coordinates. "
                    + "Summing the binomial counts up to the radius bounds the number of words."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binary-ball-count-monotone"),
                DeclarationHandle.Create(Owner + "binaryBallCount_mono"),
                H("Monotonicity of the binary ball count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Increasing the number of coordinates or the radius can only increase "
                    + "the sum that counts the ball."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exponential-packing-error"),
                DeclarationHandle.Create(Owner + "packingError_le_polynomial_mul_pow"),
                H("Explicit estimate on the packing error"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "In positive dimension n the error from the counting bounds is at most "
                    + "225n⁸(9999/5000)ⁿ. A weighted binomial bound controls the binary balls "
                    + "and the stars-and-bars term."))),
                DescribeRole.Theorem))));
}
