using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class SignedCosineCovarianceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The operator gain of a signed cosine covariance on a probability window.",
        H("Mean-centered finite-window gain"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("signed-cosine-covariance-gain"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/SignedCosineCovariance.abs_norm_signedCovariance_sub_sinc_le"),
                H("Variance bound for the gain"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let A and Z be arbitrary real numbers. Let mu be a probability law on the real line with finite second moment, mean m and variance sigma^2. On the complex L2 space of [-1,1] with measure du/2, the operator C integrates the kernel E_mu[cos((Z + r/2)*A*(u-v))] against dv/2.")),
                    Paragraph(Text(
                        "The covariance and the centered reference use square-integrable kernels on the product probability window. Their difference is the integral operator of the difference kernel, which is self-adjoint by conjugate symmetry of that kernel.")),
                    Paragraph(Text(
                        "The absolute difference between the operator norm of C and (1 + |sinc(2*A*Z + A*m)|)/2 is at most ((1/3 + 1/sqrt(5))/8)*A^2*sigma^2. Here sinc(0) = 1, and sinc(t) = sin(t)/t at nonzero t.")),
                    Paragraph(Text(
                        "For physical half-width A > 0, the dilation x = A*u carries du/2 to dx/(2*A) on [-A,A]. Pullback by this dilation gives an isometric isomorphism of the complex L2 spaces and conjugates the physical covariance to C, preserving its operator norm. At A = 0 on the unit window, the kernel is one and C is the orthogonal projection onto the constants. The gain and reference both equal one and the error bound is zero. For A < 0, evenness of cosine and sinc gives the same kernel and reference gain as for |A|.")),
                    Paragraph(Text(
                        "The centered reference is the equal average of the rank-one operators of the two unit phase modes. Their overlap is sinc(2*A*Z + A*m), and their sum and difference are orthogonal. The reference gain is one for coincident carriers and one half when the modes are orthogonal. When the variance vanishes, the covariance gain equals the reference gain.")),
                    Paragraph(Text(
                        "In the kernel comparison the linear Taylor term integrates to zero at the true mean. The remaining absolute error is bounded by A^2*sigma^2*(u-v)^2/8. The operator estimate uses the symmetric quadratic form of (u-v)^2 and the second and fourth moments 1/3 and 1/5 of the normalized unit window.")),
                    Paragraph(Text(
                        "The quadratic estimate uses the norm–integral identity NullConeGravity.KernelSections.lp_norm_sq_integral and the integrability of normalized window functions from ExponentialWindowComparison.window_integrable."))),
                DescribeRole.Theorem))));
}
