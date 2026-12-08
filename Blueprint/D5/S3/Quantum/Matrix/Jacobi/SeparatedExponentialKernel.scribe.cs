using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.Jacobi;

internal sealed class SeparatedExponentialKernelDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Matrix/Jacobi/SeparatedExponentialKernel";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Separated exponential kernel",
        H("Separated exponential kernel"),
        Blocks(
            Item("exponential_quadratic_bounds", "Exponential quadratic form bounds",
                "Let the first N real frequencies have successive gaps at least δ > 0. For real coefficients c and s ≥ 0 put q = exp(−sδ), D = ∑ cᵢ² and Q = ∑ cᵢcⱼ exp(−s|λᵢ−λⱼ|). Then (1−q)D ≤ (1+q)Q and (1−q)Q ≤ (1+q)D. Appending a coordinate retains the squared trailing boundary correlation, with each induction step a sum of nonnegative squares.", DescribeRole.Theorem)
        )));

    private static DocumentBlock Item(string name, string title, string explanation, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(explanation))), role);
}
