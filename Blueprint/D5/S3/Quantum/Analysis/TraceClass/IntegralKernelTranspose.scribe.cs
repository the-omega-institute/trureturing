using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.TraceClass;

internal sealed class IntegralKernelTransposeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Transposition preserves the full trace norm of a square-integrable kernel.",
        H("Trace norm under kernel transposition"),
        Blocks(Describe.Lean(
            DescribeId.Create("integral-kernel-transpose-trace-norm"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Analysis/TraceClass/IntegralKernelTranspose.integralKernelOp_transpose_traceNorm"),
            H("Transposition preserves trace class and the full trace norm"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "On complex L² over an s-finite measure, a square-integrable kernel and its "
                + "transpose define bounded operators. Pointwise conjugation of the adjoint "
                + "implements the transposition. Each operator is trace class if and only if "
                + "the other is, and then their full trace norms coincide. "
                + "The antiunitary carries the positive square root and each Hilbert basis "
                + "vector to the corresponding square root and vector in the trace sum."))),
            DescribeRole.Theorem))));
}
