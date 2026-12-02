using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZeroData.CenteredLi;

internal sealed class ErrorDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/ZeroData/CenteredLi/Error.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two explicit amplitudes control the derivative of the paired zero kernel.",
        H("Counting-error Fourier amplitudes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("measurable-mainterm"),
                DeclarationHandle.Create(Prefix + "measurable_mainTerm"),
                H("Measurable mainTerm"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The logarithmic smooth zero-count main term is measurable on the real line."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("measurable-error"),
                DeclarationHandle.Create(Prefix + "measurable_error"),
                H("Measurable error"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every positive-ordinate spectrum S, the discrepancy between its inclusive count and the smooth main term is measurable."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("discrepancyamplitude"),
                DeclarationHandle.Create(Prefix + "discrepancyAmplitude"),
                H("DiscrepancyAmplitude"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a spectrum S and real t, the first discrepancy amplitude is E(S,t) times -i times a(t)^2."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("phaseamplitude"),
                DeclarationHandle.Create(Prefix + "phaseAmplitude"),
                H("PhaseAmplitude"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a spectrum S and real t, the second discrepancy amplitude is E(S,t)i(-1/D(t))a(t)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("measurable-discrepancyamplitude"),
                DeclarationHandle.Create(Prefix + "measurable_discrepancyAmplitude"),
                H("Measurable discrepancyAmplitude"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S the first discrepancy amplitude is measurable."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("measurable-phaseamplitude"),
                DeclarationHandle.Create(Prefix + "measurable_phaseAmplitude"),
                H("Measurable phaseAmplitude"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S the second discrepancy amplitude is measurable."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("discrepancyamplitude-weighted-sq"),
                DeclarationHandle.Create(Prefix + "discrepancyAmplitude_weighted_sq"),
                H("DiscrepancyAmplitude weighted sq"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S and real t, D(t) times the squared norm of the first discrepancy amplitude equals E(S,t) squared divided by D(t)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phaseamplitude-weighted-sq"),
                DeclarationHandle.Create(Prefix + "phaseAmplitude_weighted_sq"),
                H("PhaseAmplitude weighted sq"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S and real t, D(t) times the squared norm of the second discrepancy amplitude equals E(S,t) squared divided by D(t) squared."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("norm-discrepancyamplitude"),
                DeclarationHandle.Create(Prefix + "norm_discrepancyAmplitude"),
                H("Norm discrepancyAmplitude"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S and real t, the norm of the first discrepancy amplitude equals the absolute counting error divided by D(t)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("norm-phaseamplitude"),
                DeclarationHandle.Create(Prefix + "norm_phaseAmplitude"),
                H("Norm phaseAmplitude"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S and real t, the norm of the second discrepancy amplitude equals the absolute counting error divided by D(t)sqrt(D(t))."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("kernel-fourier-derivative"),
                DeclarationHandle.Create(Prefix + "kernel_fourier_derivative"),
                H("Kernel fourier derivative"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural n and real t, Kprime(n,t)=2 Re((-i times a(t)^2)q(t)^n+n i(-1/D(t))a(t)q(t)^n)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("error-mul-kernel-fourier-derivative"),
                DeclarationHandle.Create(Prefix + "error_mul_kernel_fourier_derivative"),
                H("Error mul kernel fourier derivative"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S, natural n and real t, E(S,t)Kprime(n,t)=2 Re(F(S,t)q(t)^n)+2n Re(G(S,t)q(t)^n), where F and G are the first and second discrepancy amplitudes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("remainder-eq-two-integrals"),
                DeclarationHandle.Create(Prefix + "remainder_eq_two_integrals"),
                H("Remainder eq two integrals"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a spectrum S, real U and natural n, assume that F(S,t)q(t)^n and G(S,t)q(t)^n are integrable on (U,infinity). Then R(S,U,n)=-E(S,U)K(n,U)-2 Re integral_(U,infinity) F(S,t)q(t)^n dt-2n Re integral_(U,infinity) G(S,t)q(t)^n dt."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("logarithmic-error-eventually-power-bound"),
                DeclarationHandle.Create(Prefix + "logarithmic_error_eventually_power_bound"),
                H("Logarithmic error eventually power bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let S be a spectrum and D>=0. An eventual absolute counting-error bound D log(t+2) squared implies the eventual bound 4D t to the one-eighth power."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("discrepancy-weight-power-bound"),
                DeclarationHandle.Create(Prefix + "discrepancy_weight_power_bound"),
                H("Discrepancy weight power bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a spectrum S, C>=0 and t>0 with absolute counting error at most C t to the one-eighth power, E(S,t) squared divided by D(t) is at most C squared times t to the minus-seven-fourths power."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phase-weight-power-bound"),
                DeclarationHandle.Create(Prefix + "phase_weight_power_bound"),
                H("Phase weight power bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a spectrum S, C>=0 and t>0 with absolute counting error at most C t to the one-eighth power, E(S,t) squared divided by D(t) squared is at most C squared times t to the minus-fifteen-fourths power."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("discrepancy-weight-integrable"),
                DeclarationHandle.Create(Prefix + "discrepancy_weight_integrable"),
                H("Discrepancy weight integrable"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let S be a spectrum, C>=0 and U>0. If the absolute counting error is at most C t to the one-eighth power for every t>U, then E(S,t) squared divided by D(t) is integrable on (U,infinity)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phase-weight-integrable"),
                DeclarationHandle.Create(Prefix + "phase_weight_integrable"),
                H("Phase weight integrable"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let S be a spectrum, C>=0 and U>0. If the absolute counting error is at most C t to the one-eighth power for every t>U, then E(S,t) squared divided by D(t) squared is integrable on (U,infinity)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("discrepancy-weight-integral-bound"),
                DeclarationHandle.Create(Prefix + "discrepancy_weight_integral_bound"),
                H("Discrepancy weight integral bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let S be a spectrum, C>=0 and U>0. Under the absolute counting-error bound C t to the one-eighth power for every t>U, the integral of E(S,t) squared divided by D(t) over t>U is at most (4C squared/3) U to the minus-three-fourths power."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phase-weight-integral-bound"),
                DeclarationHandle.Create(Prefix + "phase_weight_integral_bound"),
                H("Phase weight integral bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let S be a spectrum, C>=0 and U>0. Under the absolute counting-error bound C t to the one-eighth power for every t>U, the integral of E(S,t) squared divided by D(t) squared over t>U is at most (4C squared/11) U to the minus-eleven-fourths power."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("discrepancy-amplitude-integrable"),
                DeclarationHandle.Create(Prefix + "discrepancy_amplitude_integrable"),
                H("Discrepancy amplitude integrable"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let S be a spectrum, C>=0 and U>0. Under the absolute counting-error bound C t to the one-eighth power for every t>U, F(S,t)q(t)^n is integrable over t>U for every natural n."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phase-amplitude-integrable"),
                DeclarationHandle.Create(Prefix + "phase_amplitude_integrable"),
                H("Phase amplitude integrable"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let S be a spectrum, C>=0 and U>0. Under the absolute counting-error bound C t to the one-eighth power for every t>U, G(S,t)q(t)^n is integrable over t>U for every natural n."))),
                DescribeRole.Theorem))));
}
