using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Discrimination;

internal sealed class OrderedReliabilityRemovalDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite ordered reliability removal",
        H("Finite ordered reliability removal"), Blocks(
            Describe.Lean(DescribeId.Create("reliability-remove-exact-mean"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/OrderedReliabilityRemoval.remove_exact"),
                H("An exact-mean ordered block preserves residual call domination"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Outside the block endpoints its call equals the target atom's call. Between them the remaining source call is an exact chord, and the nonnegative remaining target call lies below its chord."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reliability-remove-bottom-block"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/OrderedReliabilityRemoval.remove_bottom"),
                H("An eligible bottom block preserves residual call domination"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The removed calls vanish above the boundary. Below it the source residual grows at slope equal to the remaining mass, an upper bound for the target residual."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reliability-top-block-bound"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/OrderedReliabilityRemoval.top_block_budget"),
                H("The highest block cannot undershoot the target moment"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Evaluate domination exactly at the lower boundary of the top block. The complement contributes zero and the top call is its moment minus the cut times mass."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reliability-exact-segment-parameter"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/OrderedReliabilityRemoval.exact_segment_parameter"),
                H("Explicit rational interpolation reaches the target moment"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An affine segment with bracketing values and nonzero slope needs only one division. Quantile-window enumeration and the global transport induction are not formalized in this module."))), DescribeRole.Theorem))));
}
