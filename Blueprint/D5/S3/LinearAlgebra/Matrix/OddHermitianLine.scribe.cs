using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class OddHermitianLineDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LinearAlgebra/Matrix/OddHermitianLine.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An odd matrix size constrains normalized families with scalar difference Gram matrices.",
        H("Hermitian collinearity in odd dimension"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("hermitian-collinearity"),
                DeclarationHandle.Create(Prefix + "hermitian_collinear_of_odd_scalar_sq"),
                H("Collinearity from scalar anticommutators"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(DefinitionDsl.Text("Let X and Y be Hermitian complex matrices of odd size. Assume that X squared is t times the identity with t real and nonzero, that Y squared is a real scalar matrix, and that their anticommutator is b times the identity with b real. Then Y is b divided by twice t times X.")),
                    Paragraph(DefinitionDsl.Text("Subtract this multiple of X from Y. The residual anticommutes with the invertible matrix X. The determinant in odd dimension makes the residual singular, and its Hermitian symmetry and scalar square force it to vanish."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("hermitian-span"),
                DeclarationHandle.Create(Prefix + "normalized_differences_lie_in_hermitian_span"),
                H("A common Hermitian direction for a normalized family"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(DefinitionDsl.Text("Take an odd-size complex matrix family containing zero and identity. Assume the conjugate transpose of every difference times that difference is a real scalar times identity. Every matrix in the family lies in the complex span of the identity and a single Hermitian matrix with real scalar square.")),
                    Paragraph(DefinitionDsl.Text("The norm-square formulas relative to zero and identity determine the real parts. The differences of the remaining Hermitian parts have scalar squares, so polarization gives scalar anticommutators."))),
                DescribeRole.Theorem))));
}
