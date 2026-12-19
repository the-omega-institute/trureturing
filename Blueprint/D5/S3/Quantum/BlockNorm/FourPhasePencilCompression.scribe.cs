using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.BlockNorm;

internal sealed class FourPhasePencilCompressionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/BlockNorm/FourPhasePencilCompression.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four phase bounds imply contractivity of the lower triangular pencil block.",
        H("Four-phase pencil compression"),
        Blocks(Describe.Lean(
            DescribeId.Create("four-phase-three-coefficient-bound"),
            DeclarationHandle.Create(Owner + "sum_sq_coefficients_le"),
            H("Energy of three coefficients"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Let A and B be linear maps between complex inner-product spaces. " +
                "Suppose A + z B is contractive at each of the four phases 1, minus 1, i, and minus i. " +
                "For vectors x and y, the sum of the squared norms of A x, A y + B x, and B y " +
                "is at most the sum of the squared norms of x and y. " +
                "Apply the pencil to x + z y and average the four norm inequalities. " +
                "The parallelogram identity cancels the mixed pairings."))),
            DescribeRole.Theorem),
            Describe.Lean(
            DescribeId.Create("four-phase-lower-block-bound"),
            DeclarationHandle.Create(Owner + "norm_fromBlocks_lowerToeplitz_le_one_of_four_phases"),
            H("Contractivity of the two-slot lower triangular block"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Let C and W be square complex matrices with four phase bounds. " +
                "The Euclidean operator norm of C + W, C minus W, C + iW, and C minus iW is at most one. " +
                "Then the lower triangular two-slot block with C on the diagonal and W in the lower-left slot " +
                "also has norm at most one. Apply the four pencils to the complex vector polynomial x + z y. " +
                "Average the squared norm and separate the three output coefficients by the parallelogram identity. " +
                "The first two coefficients are the block action."))),
            DescribeRole.Theorem))));
}
