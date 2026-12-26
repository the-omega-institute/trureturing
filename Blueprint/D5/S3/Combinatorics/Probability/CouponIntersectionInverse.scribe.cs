using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class CouponIntersectionInverseDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CouponIntersectionInverse", H("Full iid missing-set law and exact finite inverse"), Blocks(
            Describe.Lean(DescribeId.Create("actual-failure-is-full-law-readout"), DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CouponIntersectionInverse.actual_failure_is_full_law_readout"),
                H("Protected failure mass is an event readout of the actual full law"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The full finite intersection law uses the same initial subset and iid atom intersection recursion as the protected missing-triple refutation. Its nonempty event gives exactly the protected scalar failure mass."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-full-law-normalized"), DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CouponIntersectionInverse.actual_full_law_normalized"),
                H("Actual full intersection probability is normalized"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Nonnegative normalized atom weights give a full nonnegative normalized law, including an empty intersection. This is the actual iid recursion, not the fixed-hidden-mask physical decoder."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-containment-power"), DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CouponIntersectionInverse.actual_containment_power"),
                H("Exact finite containment-coordinate power"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every candidate contained subset, the full intersection law's containment coordinate is the kth power of the atom containment coordinate if the candidate is contained in the initial set, and zero otherwise. This is the standard finite commonality transform applied to the actual recursion."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-full-intersection-identifies"), DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CouponIntersectionInverse.actual_full_intersection_identifies"),
                H("A single positive-horizon full intersection law identifies the input"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Nonnegative power-root uniqueness and finite maximal-subset elimination prove exact injectivity of the actual full intersection probability transform. No scalar deadline-only inverse is claimed."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-top-layer-power"), DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CouponIntersectionInverse.actual_top_layer_power"),
                H("Exact top-cardinality output atom power"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If every occupied atom has cardinality b, then at every positive iid horizon the output mass at any b-set is the kth power of its original mass. No independent arbitrary missing-mask assumption is introduced."))), DescribeRole.Theorem))));
}
