using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier.CauchyCompound;

internal sealed class ScaledLegendreDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The midpoint coefficients and the finite Gram kernel of the scaled shifted Legendre family.",
        H("Scaled shifted Legendre family"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("scaled-legendre-coefficients"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.coeff_scaled_legendre"),
                H("Centered coefficient product"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At degree n the scaling contributes the factor k to the power −2n. "
                    + "The difference of the squares of j + 1/2 and l + 1/2 factors as "
                    + "(j − l)(j + l + 1). For n at most j the two products give the falling "
                    + "and rising factorials and recover the frozen binomial coefficients. "
                    + "For n greater than j the factor at l = j vanishes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("scaled-legendre-evaluation"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.eval_scaled_legendre"),
                H("Finite evaluation at the hard edge"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Summing the coefficients through degree j yields the finite series "
                    + "of equation (5) in Books #10399, at every complex evaluation point."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("scaled-legendre-kernel"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.scaled_kernel_eq_midpoint"),
                H("Finite kernel with midpoint weights"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The two evaluations in each term of equation (4) use the same shifted "
                    + "polynomial. The weight (2j + 1)/k² equals 2qⱼ/k for 0 ≤ j < k."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("scaled-legendre-tail-gram"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.tail_gram_eq_scaled"),
                H("Change of variables in the cut Gram matrix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The coordinate x = k²(1 − r) takes the tail with cut ratio "
                    + "1 − h/k² to the interval from 0 to h. The Jacobian contributes "
                    + "1/k², and the reflected Legendre values give a sign on each matrix "
                    + "index. At h = 0 both interval integrals vanish, so the scaled "
                    + "and unscaled matrices are zero."))),
                DescribeRole.Theorem))));
}
