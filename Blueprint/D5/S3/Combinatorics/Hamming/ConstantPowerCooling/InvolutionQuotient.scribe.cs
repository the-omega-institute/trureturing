using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class InvolutionQuotientDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/InvolutionQuotient.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Row intersections in the quotient of a full packing.",
        H("The free involution quotient"),
        Blocks(
            Describe.Lean(DescribeId.Create("quotient-intersections"),
                DeclarationHandle.Create(Prefix + "quotient_intersections"),
                H("The row intersection bound is sharp for every pair"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The 56 rows each contain eleven points. Summing the squares of the "
                    + "56 point degrees gives at least 6776 by the mean square inequality. "
                    + "Counting ordered row intersections gives at most 56 times 121, "
                    + "so distinct rows always meet in exactly two points."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("involution-quotient"),
                DeclarationHandle.Create(Prefix + "involution_quotient"),
                H("Projecting blocks to point orbits"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A block of odd size cannot be fixed. Linearity then keeps it disjoint "
                    + "from its mate. Each projected block has eleven points and meets "
                    + "another projected block in at most two points. The projection "
                    + "has fibers of size two on both points and blocks."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/InvolutionCompletion"))]));
}
