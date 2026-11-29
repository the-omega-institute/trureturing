using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Wigner;

internal sealed class IntegralKernelGramDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/Wigner/IntegralKernelGram.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact Hilbert–Schmidt norms and Gram products of complex integral kernels.",
        H("IntegralKernelGram"),
        Blocks(
            Entry("integralkernelop-basis-sq", "integralKernelOp_basis_sq", "Integral Kernel Op basis sq",
                "Parseval for almost every kernel section followed by Tonelli identifies the sum of squared column norms with the squared kernel integral.", DescribeRole.Theorem),
            Entry("integralkernelop-trace-star-mul", "integralKernelOp_trace_star_mul", "Integral Kernel Op trace star mul",
                "The trace of the adjoint times the integral operator equals the complex embedding of the squared kernel integral.", DescribeRole.Theorem),
            Entry("integralkernelop-gram", "integralKernelOp_gram", "Integral Kernel Op gram",
                "Under the stated L² and column-Gram identity hypotheses, the integral operator for the Gram kernel equals the adjoint of the feature operator composed with that feature operator.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
