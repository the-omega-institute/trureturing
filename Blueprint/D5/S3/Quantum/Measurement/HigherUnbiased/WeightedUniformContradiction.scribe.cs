using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.HigherUnbiased;

internal sealed class WeightedUniformContradictionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Measurement/HigherUnbiased/WeightedUniformContradiction.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "WeightedUniformContradiction", H("Weighted Uniform Contradiction"), Blocks(
            Paragraph(Text("Uniform-axis weighted equality: actual symmetric rotated matrix forced by Davenport maximum, literal off-diagonal Gram relations and normalized residual cubic exclude noncyclic equality.")),
            Describe.Lean(DescribeId.Create("weighted-trace-le-equality"), DeclarationHandle.Create(Prefix + "weighted_trace_le_equality"),
                H("weighted trace le equality"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("weighted trace le equality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-gram-factor"), DeclarationHandle.Create(Prefix + "weighted_gram_factor"),
                H("weighted gram factor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("weighted gram factor."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scaled-gram-off01"), DeclarationHandle.Create(Prefix + "scaled_gram_off01"),
                H("scaled gram off01"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("scaled gram off01."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scaled-gram-off02"), DeclarationHandle.Create(Prefix + "scaled_gram_off02"),
                H("scaled gram off02"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("scaled gram off02."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("scaled-gram-off12"), DeclarationHandle.Create(Prefix + "scaled_gram_off12"),
                H("scaled gram off12"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("scaled gram off12."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-offdiag-scalar"), DeclarationHandle.Create(Prefix + "weighted_offdiag_scalar"),
                H("weighted offdiag scalar"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Scalar elimination of one off-diagonal matrix equation in the symmetric maximizer."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalize-uniform-offdiag"), DeclarationHandle.Create(Prefix + "normalize_uniform_offdiag"),
                H("normalize uniform offdiag"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("normalize uniform offdiag."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("uniform-axis-values"), DeclarationHandle.Create(Prefix + "uniform_axis_values"),
                H("uniform axis values"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Uniform axis squares give the exact common B,J,A values."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("uniform-midpoint-equality-no-go"), DeclarationHandle.Create(Prefix + "uniform_midpoint_equality_no_go"),
                H("uniform midpoint equality no go"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Equal trace on noncyclic uniform-axis midpoint is impossible for nonzero kernel weights."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("full-pair-strict-in-normalized-gauge"), DeclarationHandle.Create(Prefix + "full_pair_strict_in_normalized_gauge"),
                H("full pair strict in normalized gauge"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Noncyclic full-coordinate midpoint gives strict inequality once its matching gauge is normalized."))), DescribeRole.Theorem)
        )));
}
