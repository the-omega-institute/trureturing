using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCompoundOperatorDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Fourier/CauchyCompoundOperator.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Compactness, positivity, and strict spectral chords of the continued Cauchy compound operators.",
        H("The continued Cauchy compound operator"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("continued-cauchy-compound-op-ae"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompoundOp_ae"),
                H("Integral action on complex L²"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The kernel acts by integration against the input function for almost every output tuple."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continued-cauchy-compound-op-compact"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompoundOp_isCompact"),
                H("Compactness"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Square integrability gives a Hilbert–Schmidt operator, which is compact."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continued-cauchy-compound-op-adjoint"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompoundOp_adjoint"),
                H("Adjoint under sign reversal"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The kernel is real, so the adjoint uses the transpose kernel. Transposing "
                    + "the scalar entries exchanges the two offsets and reverses the sign of the parameter."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("positive-cone-closed"),
                DeclarationHandle.Create(Prefix + "isClosed_realPositiveCone"),
                H("Closedness of the real positive cone"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The cone consists of functions with zero imaginary part and nonnegative real part almost everywhere. "
                    + "Norm convergence in complex L² gives convergence in measure and a subsequence converging almost everywhere. "
                    + "The scalar cone is closed."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continued-cauchy-compound-op-preserves-cone"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompoundOp_preservesCone"),
                H("Cone preservation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The strictly positive real kernel maps the real positive cone into itself."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continued-cauchy-compound-op-improves-cone"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompoundOp_improvesCone"),
                H("Positivity improvement"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A nonzero vector in the cone has a strictly positive image almost everywhere. "
                    + "An integral of a nonnegative kernel section times the input can vanish only when the input vanishes almost everywhere."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continued-cauchy-compound-op-vandermonde"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompoundOp_vandermonde_subinvariant"),
                H("Vandermonde lower bound in cone order"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Restrict the Vandermonde to the ordered chamber to obtain a nonzero vector g. "
                    + "If c is the separated kernel lower bound coefficient, then Tg dominates c times the squared L² norm of g times g."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continued-cauchy-compound-op-radius-lower"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompoundOp_spectralRadius_lower"),
                H("Uniform spectral radius lower bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Iteration of the cone inequality bounds the norms of powers from below. "
                    + "Gelfand's formula gives a positive lower bound uniform over the closed signed interval."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continued-cauchy-compound-op-radius-pos"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompoundOp_spectralRadius_pos"),
                H("Positive spectral radius"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The radius is positive for each positive compound degree at every parameter in the closed signed interval."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continued-cauchy-compound-op-peripheral"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompoundOp_peripheralEigenvector"),
                H("Complex peripheral eigenvector"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The complex spectrum attains the positive radius, and the compact Fredholm alternative gives an eigenvector there."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continued-cauchy-compound-op-modulus-subinvariant"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompoundOp_modulus_subinvariant"),
                H("Subinvariance of the pointwise modulus"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For any nonzero complex eigenvector, its pointwise modulus defines a nonzero vector in the real positive cone. "
                    + "The integral triangle inequality shows that its image dominates its scaling by the modulus of the eigenvalue."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continued-cauchy-compound-op-positive-right"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompoundOp_positiveRightEigenvector"),
                H("Strictly positive right eigenvector"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let r be the positive real spectral radius. For s > r, apply the scaled Neumann series "
                    + "to the pointwise modulus of a peripheral eigenvector. Gelfand's formula gives summability, "
                    + "and the closed cone passes the geometric lower bound to the sum. Its norm grows without bound as s decreases to r. "
                    + "Compactness then gives a unit cone eigenvector at r from the normalized sums. "
                    + "Positivity improvement makes this eigenvector real and strictly positive almost everywhere."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continued-cauchy-compound-op-positive-perron-pair"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompoundOp_positivePerronPair"),
                H("Strictly positive right and left eigenvectors"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For positive compound degree and positive N and m, every b in the closed interval from −N to N admits "
                    + "a pair of unit eigenvectors for the operator and its adjoint at the same positive real spectral radius. "
                    + "Both eigenvectors are real and strictly positive almost everywhere. The adjoint is the operator at −b, "
                    + "and its powers have the same norms as the original powers, so their spectral radii agree."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("adjusted-compound-log-radius"),
                DeclarationHandle.Create(Prefix + "adjustedCompoundLogRadius"),
                H("Adjusted log spectral radius"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On the closed signed interval, take the logarithm of the real spectral radius of the "
                    + "determinant operator and subtract half the curvature floor times the squared parameter. "
                    + "The function is extended by zero outside the interval."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("continued-cauchy-compound-op-log-radius-strict-convex"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompoundOp_strictConvexOn_logSpectralRadius"),
                H("Strict spectral chords on the closed interval"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For positive compound degree and positive N and m, the adjusted log spectral radius "
                        + "is strictly convex on the entire interval from −N to N. The weighted geometric "
                        + "mean of the two right Perron functions belongs to complex L² by weighted "
                        + "arithmetic–geometric mean. Each endpoint Perron equation normalizes its "
                        + "kernel section to integral one. Applying weighted arithmetic–geometric mean "
                        + "to the normalized sections preserves the strict pointwise kernel chord after "
                        + "integration. Pairing with the middle operator’s positive left Perron function "
                        + "and cancelling the finite positive pairing gives the strict radius comparison.")),
                    Paragraph(Text(
                        "https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7676524711"))),
                DescribeRole.Theorem))));
}
