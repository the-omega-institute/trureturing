using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds;

internal sealed class CountableRayTailProductsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/QuantumBounds/CountableRayTailProducts.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Squared Fubini–Study angles classify positive tails of countable product-ray overlaps.",
        H("Countable ray overlap tails"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("positive-amplitude-tail-and-squared-angles"),
                DeclarationHandle.Create(Owner + "exists_ray_tailProduct_pos_iff_summable_fsAngle_sq"),
                H("A positive amplitude tail"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take two sequences of unit vectors in a complex inner product space. " +
                        "Each site has overlap modulus r between zero and one and Fubini–Study angle arccos r. " +
                        "Some tail of the overlap products has positive limit exactly when the squared angles are summable.")),
                    Paragraph(Text(
                        "On the principal angle interval, the square of the angle lies between 1 minus r squared " +
                        "and that deficit times the square of pi over two. The amplitude deficits and squared angles " +
                        "therefore have the same summability threshold. Apply the existing positive-tail criterion."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("positive-born-fidelity-tail-and-squared-angles"),
                DeclarationHandle.Create(Owner + "exists_ray_fidelityTail_pos_iff_summable_fsAngle_sq"),
                H("A positive Born fidelity tail"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each finite Born fidelity product is the square of the corresponding amplitude product. " +
                    "The limits preserve this identity. Either tail is positive exactly when the other is positive, " +
                    "so existence of a positive Born fidelity tail also characterizes summability of the squared angles."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fixed-cutoff-zero-overlap-criterion"),
                DeclarationHandle.Create(Owner + "tailProduct_pos_iff"),
                H("Zero overlaps and the cutoff"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let the overlap factors lie in the interval from zero to one. At a specified cutoff, " +
                    "the tail is positive exactly when the squared-angle series converges " +
                    "and every factor from the cutoff onwards is nonzero. Finitely many zero overlaps can be passed " +
                    "by choosing a cutoff beyond the last one when the series converges."))),
                DescribeRole.Theorem))));
}
