using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Semigroups;

internal sealed class WuRealTraceLogResolventDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Semigroups/WuRealTraceLogResolvent.";
    private static readonly LibraryNoteRef Wu = LibraryNoteRef.Create("D5/L/SpinModels/wu2026sharp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Whole-matrix cubic CFC trace logarithm on the real resolvent axis with a cancellation bound.",
        H("Real resolvent integral for the cubic matrix logarithm"),
        Blocks(
            Paragraph(Text("For the cubic logarithmic term in Wu’s equation (3.54), A can be the full positive " +
                "definite physical sandwich matrix in occupation coordinates. Use the ordinary trace and the " +
                "continuous functional calculus of the real logarithm on A. " +
                "<https://arxiv.org/html/2610.33686v1#S3.E54>")),
            Entry("cubic-resolvent-kernel", "cubicResolventKernel", "Combined matrix kernel",
                "For a finite complex square matrix A and real shift s, put " +
                "K_A(s) = (1+s)⁻¹ A³ − A³(A+sI)⁻¹.", DescribeRole.Definition),
            Entry("cubic-resolvent-cancellation", "cubicResolventKernel_eq_factored", "Exact matrix cancellation",
                "For positive definite A and s ≥ 0, K_A(s) = (1+s)⁻¹ A³(A−I)(A+sI)⁻¹."),
            Entry("cubic-resolvent-tail", "norm_cubicResolventKernel_le", "Operator-norm tail",
                "If A ≥ cI for c > 0, then for s ≥ 0 the operator norm of K_A(s) is at most " +
                "‖A³(A−I)‖ₒₚ/[(1+s)(c+s)]. For s ≥ 1 this gives the bound ‖A³(A−I)‖ₒₚ/s²."),
            Entry("cubic-trace-log-integral", "cubic_trace_log_resolvent", "Whole-matrix cubic trace integral",
                "For positive definite A in any finite dimension, the factored matrix kernel and Re Tr K_A(s) " +
                "are integrable on (0,∞). Left multiplication of the matrix CFC logarithm integral by A³ gives " +
                "A³ log A = ∫₀∞ K_A(s) ds. The complex trace Tr(3 A³ log A) equals " +
                "3 ∫₀∞ Re Tr K_A(s) ds, with the real result embedded in ℂ."))));

    private static DocumentBlock Entry(string id, string declaration, string title, string prose,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Wu),
            Blocks(Paragraph(Text(prose))), role);
}
