using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.HigherUnbiased;

internal sealed class WeightedTraceRigidityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Measurement/HigherUnbiased/WeightedTraceRigidity.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "WeightedTraceRigidity", H("Weighted Trace Rigidity"), Blocks(
            Paragraph(Text("Exact weighted trace inequality and finite perturbation equality rigidity over the actual quaternion quadratic form.")),
            Describe.Lean(DescribeId.Create("weighted-quad-lt"), DeclarationHandle.Create(Prefix + "weighted_quad_lt"),
                H("weighted quad lt"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Strictly positive linear tail of the quartic certifies a strict quaternion quadratic bound."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-trace-inequality"), DeclarationHandle.Create(Prefix + "weighted_trace_inequality"),
                H("weighted trace inequality"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("weighted trace inequality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-trace-equality-square"), DeclarationHandle.Create(Prefix + "weighted_trace_equality_square"),
                H("weighted trace equality square"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("weighted trace equality square."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exists-perturbation"), DeclarationHandle.Create(Prefix + "exists_perturbation"),
                H("exists perturbation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A real perturbation greater than -1 with a strictly positive quadratic tail."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("trace-contribution"), DeclarationHandle.Create(Prefix + "traceContribution"),
                H("traceContribution"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Literal diagonal contribution to the trace from a fixed third quaternion rotation."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("trace-contribution-sum"), DeclarationHandle.Create(Prefix + "traceContribution_sum"),
                H("traceContribution sum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("traceContribution sum."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("perturb-trace-z"), DeclarationHandle.Create(Prefix + "perturb_trace_z"),
                H("perturb trace z"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("perturb trace z."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("perturb-trace-v"), DeclarationHandle.Create(Prefix + "perturb_trace_v"),
                H("perturb trace v"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("perturb trace v."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("perturb-trace-u"), DeclarationHandle.Create(Prefix + "perturb_trace_u"),
                H("perturb trace u"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("perturb trace u."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-trace-equality-rigid"), DeclarationHandle.Create(Prefix + "weighted_trace_equality_rigid"),
                H("weighted trace equality rigid"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The fixed-frame diagonal trace equations and literal spectral bound force uniform matching sums."))), DescribeRole.Theorem)
        )));
}
