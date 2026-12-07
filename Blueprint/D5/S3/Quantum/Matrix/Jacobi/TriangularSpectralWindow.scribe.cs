using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.Jacobi;

internal sealed class TriangularSpectralWindowDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Matrix/Jacobi/TriangularSpectralWindow";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp triangular spectral window",
        H("Sharp triangular spectral window"),
        Blocks(
            Item("triangularMean", "Triangular time average",
                "Integrate a real energy function on [0,T] against 2(T−t)/T². For T > 0 this is the triangular probability density.", DescribeRole.Definition),
            Item("triangular_relative_error", "Relative error at separated frequencies",
                "For finite real frequencies pairwise separated by δ > 0, real coefficients c, and T > 0, the triangular mean of ∑ᵢⱼ cᵢcⱼ cos((λᵢ−λⱼ)t) differs from D = ∑ cᵢ² in absolute value by at most π²D/(δT)². The cosine response at nonzero frequency ω is 2(1−cos(ωT))/(ωT)², and the zero-frequency response is 1. Order the spectrum and apply the inverse-square width to the real and imaginary phase components.", DescribeRole.Theorem),
            Item("triangular_coefficient_sharp", "Optimality of π²",
                "For every C < π², some even dimension 2m with frequencies λᵢ = i, alternating coefficients cᵢ = (−1)ⁱ and T = π satisfies C times the diagonal weight strictly less than π² times the diagonal weight minus the triangular mean. Count both directions of odd index differences, use a finite partial sum of odd reciprocal squares exceeding C/8, and choose the dimension so that the boundary loss is sufficiently small.", DescribeRole.Theorem)
        )));

    private static DocumentBlock Item(string name, string title, string explanation, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(explanation))), role);
}
