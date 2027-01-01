using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments;

internal sealed class TranslationRigidityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/TranslationRigidity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When can the same directed cycle rows be attached at different base orders?",
        H("Fixed-row translation rigidity for unshifted DDM attachments"),
        Blocks(
            Paragraph(Text("For a fixed cyclic offset table, adding the base order to each one-based label leaves every predecessor-minus-successor weight unchanged. Its signed sum is affine in the order: the coefficient counts the vertices in that signed class and the constant term sums their offsets.")),
            Describe.Lean(DescribeId.Create("affine-side-sum"), DeclarationHandle.Create(Prefix + "sideSum_affine"),
                H("Signed sums are affine in the base order"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The equality concerns the actual WeightedSum signed offset classes."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("stable-rows"), DeclarationHandle.Create(Prefix + "StableRows"),
                H("Translation-stable rows"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At every nonzero participating magnitude, the opposite signs have equal counts and equal unshifted offset sums. The row labeling and magnitude count are retained."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("two-distinct-orders"), DeclarationHandle.Create(Prefix + "stable_of_two_orders"),
                H("Two different feasible orders force stability"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Subtract the two affine balances. The nonzero order difference forces the signed count difference to vanish; the remaining offset-sum difference is then zero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("all-fitting-orders"), DeclarationHandle.Create(Prefix + "cycleLabelAt_of_stable"),
                H("Stable rows work at each fitting order"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The order must contain every actual weight magnitude. No relabeling of the rows takes place."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-orders-iff"), DeclarationHandle.Create(Prefix + "stable_iff_two_orders"),
                H("Exact two-order criterion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The product of the number and length of cycles bounds every magnitude. It supplies two distinct fitting orders for stable rows. The finite-arithmetic argument strengthens the existing forward translation implication by giving its converse."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-two-attachments"), DeclarationHandle.Create(Prefix + "stable_of_two_attachments"),
                H("Two literal weighted graph attachments force stability"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the existing theorem connecting the arithmetic row condition to the actual unshifted graph weighted sum on any consecutively labeled DDM base."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-all-attachments"), DeclarationHandle.Create(Prefix + "attachment_of_stable"),
                H("Stable rows attach to every fitting labeled DDM base"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("This applies to the fixed-row request; it does not decide which different rows may work for different base orders, nor the eventual minimal cycle length."))), DescribeRole.Theorem)
        )));
}
