using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCompoundMomentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Compactification of the continued Cauchy compound and the squared Vandermonde second moment.",
        H("Compact Cauchy compound and Vandermonde moments"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("integral-sqvandermonde-second-moment"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyCompoundMoment.integral_sqVandermonde_secondMoment"),
                H("Exact second moment in equation (4)"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In every dimension k ≥ 1, integrating the sum of squared coordinates against "
                    + "the squared Vandermonde on [0,1]^k gives k(3k²−1)/(2(4k²−1)) times its mass. "
                    + "The sum of squares shifts one monomial exponent by two. Repeated exponents "
                    + "kill all interior shifts. The last shift contributes alone at k=1. In higher "
                    + "dimension the penultimate shift contributes with the sign of the transposition. "
                    + "Andréief's identity reduces the remaining integrals to Cauchy determinants."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continued-cauchy-compound-eq-compact"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyCompoundMoment.continuedCauchyCompound_eq_compact"),
                H("Ordered compact integral and positive normalization"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For strictly increasing outer tuples in (0,m) and signed b in [−N,N], "
                    + "both offsets N−b+u and N+b+x are positive. Set M=N+m. The substitution "
                    + "y=M/(M+w) in each scalar half-line integral cancels the reciprocal squares "
                    + "against the Jacobian. Andréief then contracts the determinant on the bounded "
                    + "interval, and the finite Cauchy identity gives the two outer Vandermondes "
                    + "and the squared inner Vandermonde with its reciprocal-product tilt. The "
                    + "outer factor is M raised to −k². Sorting the unit cube into permutation "
                    + "chambers cancels the factorial. The tilted density is positive throughout "
                    + "the nonempty open ordered chamber, so its mass is positive. "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7676524711"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ordered-sqvandermonde-second-moment"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyCompoundMoment.ordered_sqVandermonde_secondMoment"),
                H("Normalized second moment on the ordered chamber"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The mass and the second-moment integral are symmetric in the coordinates. "
                    + "Both cube integrals equal k! times their ordered-chamber integrals. Dividing "
                    + "by the positive ordered mass transfers equation (4) to the normalized law."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ordered-sqvandermonde-association"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyCompoundMoment.ordered_sqVandermonde_association"),
                H("Continuous association of the ordered squared Vandermonde law"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The product of squared positive-part gaps defines a continuous density on "
                    + "the whole unit cube. Each pair of gaps obeys the lattice inequality. In "
                    + "the crossed positive case the gain is the product of the two endpoint "
                    + "differences. Multiplying the pair inequalities and applying continuous "
                    + "FKG gives association for nonnegative increasing observables continuous "
                    + "on the closed cube. The density vanishes outside the ordering region and "
                    + "equals the squared Vandermonde in the open chamber. "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7676524711"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continued-cauchy-compound-power-sum-comparison"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyCompoundMoment.continuedCauchyCompound_powerSum_comparison"),
                H("Power sums under the compact Cauchy tilt"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The Cauchy parameter bounds give positive denominators throughout the closed "
                    + "unit cube, including for b at either endpoint. For each paired reciprocal "
                    + "factor the sum of the two coefficients is nonnegative. This implies "
                    + "coordinatewise monotonicity even when one coefficient is negative. "
                    + "Ordered Vandermonde association and positivity of both masses then give "
                    + "the power-sum comparison for every natural exponent, including two and four."))),
                DescribeRole.Theorem))));
}
