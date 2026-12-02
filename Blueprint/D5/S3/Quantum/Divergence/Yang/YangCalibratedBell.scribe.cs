using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Divergence.Yang;

internal sealed class YangCalibratedBellDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Divergence/Yang/YangCalibratedBell.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The literal noncommuting Bell pair supplies both trace transforms and a unique calibrated scalar crossing; the Bayes exponent remains conditional on its physical input.",
        H("Calibrated Bell trace envelopes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("yang-bell-petz-trace"),
                DeclarationHandle.Create(Module + "actualC_eq_petzClosed"),
                H("The Petz trace of the actual pair"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In the computational basis indexed by 0,1,2,3, τ and ρ have "
                    + "diagonal (7/16,1/16,1/16,7/16). Their only off-diagonal "
                    + "entries are τ₀₃ = τ₃₀ = 3/8, ρ₀₃ = −3i/8 and "
                    + "ρ₃₀ = 3i/8. Both are positive definite with trace one. "
                    + "For every real t, C(t) = Re Tr(τ^(1−t)ρ^t) equals "
                    + "9/16 + (13^t + 13^(1−t))/32. The two-point functional "
                    + "calculus retains the relative eigenframe when multiplying the "
                    + "powers; it does not replace the pair by commuting spectra."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("yang-bell-actual-trace-regularity"),
                DeclarationHandle.Create(Module + "actual_trace_regularity"),
                H("Regularity of the sandwiched matrix trace"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Set S(t) = ρ^(−t/(2(1+t))) τ ρ^(−t/(2(1+t))) and "
                        + "Q(t) = Re Tr(S(t)^(1+t)), with real matrix powers from "
                        + "continuous functional calculus. Put D = (3/8) log 13. "
                        + "The actual functions C,Q satisfy TraceRegularity: D > 0; "
                        + "continuity on [0,1]; C(0) = C(1) = Q(0) = 1; "
                        + "C′(0) = −D and Q′(0) = D; and C(t) ≥ 1 − Dt, "
                        + "Q(t) ≥ 1 + Dt for every t ∈ [0,1].")),
                    Paragraph(Text(
                        "The spectral calculation works on t > −1. Write "
                        + "u = (13/16)^(−t/(1+t)), v = (1/16)^(−t/(1+t)), "
                        + "T = (7/16)(u+v), K = (13/256)uv, and "
                        + "L± = (T ± √(T²−4K))/2. The active two-dimensional "
                        + "block has these positive distinct eigenvalues; the other "
                        + "two eigenvalues are (1/16)v. Hence Q(t) = "
                        + "L+^(1+t) + L−^(1+t) + 1/8. The characteristic "
                        + "polynomial and Hermitian functional calculus establish "
                        + "this identity for the literal matrix trace. Differentiating "
                        + "the active roots gives Q′(0); fixed-sum convexity of "
                        + "powers, the geometric mean bound and exponential tangents "
                        + "give its support line for t ≥ 0."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("yang-bell-unique-crossing"),
                DeclarationHandle.Create(Module + "actual_unique_crossing"),
                H("A unique crossing for every positive calibration"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For any λ > 0 and j ∈ ℕ, set aⱼ = j(5/24)/λ, "
                    + "H(r) = sup₀≤t≤₁ [1 − C(t) + t(aⱼ₊₁ − r)] and "
                    + "G(r) = sup₀≤t≤₁ [1 − Q(t) + t(r − aⱼ)]. "
                    + "There is exactly one r in (D+aⱼ,D+aⱼ₊₁) with "
                    + "H(r) = G(r). This applies the general attained-envelope "
                    + "theorem to the established trace regularity and the strictly "
                    + "ordered offsets; no sandwiched-trace premise remains."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("yang-bell-conditional-bayes-exponent"),
                DeclarationHandle.Create(Module + "actual_bayes_exponent_bridge"),
                H("The conditional exponent and its strict interval"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For λ > 0, j ∈ ℕ and a real sequence β, assume "
                        + "BayesInput with scale M(k) = λ4^k, the actual H,G, "
                        + "endpoints D+aⱼ,D+aⱼ₊₁ and β. There is an interior "
                        + "crossing r with H(r) = G(r) > 0, with r+H(r) also "
                        + "strictly between these endpoints, and "
                        + "−log β(k)/(λ4^k) → r+H(r).")),
                    Paragraph(Text(
                        "BayesInput retains the separate group-rate estimates on "
                        + "the open interval, positive scale and risk, scale "
                        + "divergence, nonnegative B, both monotonicities, and the "
                        + "dual over all real multipliers. The scalar trace and "
                        + "crossing results do not construct collective tests, "
                        + "record reduction, observed Poisson rates or this physical "
                        + "dual. Those suppliers are separate hypotheses of the "
                        + "conditional exponent application."))), DescribeRole.Theorem))));
}
