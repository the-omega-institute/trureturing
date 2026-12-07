using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZeroData.CenteredLi;

internal sealed class ActualDecompositionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/ZeroData/CenteredLi/ActualDecomposition.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual canonical Li differences split into a zero packet, smooth head and discrepancy tail.",
        H("Exact decomposition of actual centered Li differences"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("abs-kernel-le-fixed-mode"),
                DeclarationHandle.Create(Prefix + "abs_kernel_le_fixed_mode"),
                H("Abs kernel le fixed mode"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural n and real t, the absolute value of K(n,t) is at most (2n+1)/D(t). This fixed-mode decay controls the boundary at infinite height."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("error-kernel-power-bound"),
                DeclarationHandle.Create(Prefix + "error_kernel_power_bound"),
                H("Error kernel power bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let S be a spectrum, C>=0, t>0 and n natural. If the absolute counting error is at most C t to the one-eighth power, then the absolute value of E(S,t)K(n,t) is at most C(2n+1)t to the minus-fifteen-eighths power."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("error-kernel-tendsto-zero"),
                DeclarationHandle.Create(Prefix + "error_kernel_tendsto_zero"),
                H("Error kernel tendsto zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S and C>=0 satisfying an eventual absolute counting-error bound C t to the one-eighth power, E(S,t)K(n,t) tends to zero for each fixed natural n."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("error-kernel-deriv-integrable"),
                DeclarationHandle.Create(Prefix + "error_kernel_deriv_integrable"),
                H("Error kernel deriv integrable"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a spectrum S, C>=0 and U>0, assume that the absolute counting error is at most C t to the one-eighth power for every t>U. Then E(S,t) times the derivative of K(n,t) is integrable on (U,infinity) for every natural n."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("actual-error-eventually-power-bound"),
                DeclarationHandle.Create(Prefix + "actual_error_eventually_power_bound"),
                H("Actual error eventually power bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Given an input hRH to the standard Riemann Hypothesis proposition, there exists C>=0 such that the actual positive zeta spectrum has absolute counting error at most C t to the one-eighth power for all sufficiently large real t. The cumulative logarithmic counting error supplies this bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("actual-centered-decomposition"),
                DeclarationHandle.Create(Prefix + "actual_centered_decomposition"),
                H("Actual centered decomposition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every input hRH to the standard Riemann Hypothesis proposition, there exists H>0 such that for every U>=H and natural n, c(n)=p(U,n)-J(U,n)+R(U,n)+r(n), using the actual positive zeta spectrum in the packet and remainder. The packet is inclusive at U and the integral defining R is over t>U. Analytic multiplicities are retained."))),
                DescribeRole.Theorem))));
}
