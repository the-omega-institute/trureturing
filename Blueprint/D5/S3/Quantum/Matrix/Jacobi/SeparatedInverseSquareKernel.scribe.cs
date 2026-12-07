using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.Jacobi;

internal sealed class SeparatedInverseSquareKernelDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Matrix/Jacobi/SeparatedInverseSquareKernel";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Inverse-square spectral width",
        H("Inverse-square spectral width"),
        Blocks(
            Item("inverse_square_width", "Inverse-square quadratic form width",
                "For ordered real frequencies with successive gaps at least δ > 0 on the first N indices, take real coefficient vectors c,d,e with ∑ cᵢ² = ∑ dᵢ² + ∑ eᵢ². The absolute value of the off-diagonal sum of (cᵢcⱼ−dᵢdⱼ−eᵢeⱼ)/(λᵢ−λⱼ)² is at most π²/(2δ²) times ∑ cᵢ². Integrate the exponential bounds against s on the positive half-line. Equal diagonal weights cancel and the geometric series over odd multiples of δ evaluates the integrated width.", DescribeRole.Theorem)
        )));

    private static DocumentBlock Item(string name, string title, string explanation, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(explanation))), role);
}
