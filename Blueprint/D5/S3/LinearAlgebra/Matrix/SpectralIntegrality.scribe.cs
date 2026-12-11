using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class SpectralIntegralityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/LinearAlgebra/Matrix/SpectralIntegrality.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Integer matrices give algebraically integral eigenvalues, and integral ratios of integers give divisibility.",
        H("Integrality of matrix eigenvalues and rational ratios"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("integer-matrix-spectrum-integral"),
                DeclarationHandle.Create(Owner + "integral_spectrum_integer_matrix"),
                H("Eigenvalues of an integer matrix are integral over the integers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let C be an integer square matrix on a finite index type with decidable equality. "
                        + "For a field K, cast each entry of C to K using the canonical integer ring homomorphism. "
                        + "Each element of the spectrum of the resulting matrix is integral over the integers.")),
                    Paragraph(Text("A spectral value is a root of the characteristic polynomial over K. "
                        + "The characteristic polynomial commutes with the entrywise cast, so the monic integer "
                        + "characteristic polynomial of C witnesses integrality."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("integral-ratio-integer-divisibility"),
                DeclarationHandle.Create(Owner + "rational_divisibility"),
                H("An integral ratio gives integer divisibility"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let x and y be integers with y nonzero, and let K be a field of characteristic zero. "
                        + "If the quotient of their casts to K is integral over the integers, then y divides x in the integers.")),
                    Paragraph(Text("The quotient is the cast of the rational number x divided by y. "
                        + "Integrality descends along this cast, and the integers are integrally closed in the rationals. "
                        + "Writing the quotient as an integer and clearing the nonzero denominator gives the divisibility witness."))),
                DescribeRole.Theorem))));
}
