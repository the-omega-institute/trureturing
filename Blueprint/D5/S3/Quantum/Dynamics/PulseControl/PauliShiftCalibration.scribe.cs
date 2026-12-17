using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PulseControl;

internal sealed class PauliShiftCalibrationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Dynamics/PulseControl/PauliShiftCalibration.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp recovery of a first-harmonic slope from exact readings with a shared unknown angle offset.",
        H("A shared angle offset in parameter shift"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("pauli-shift-intended-derivative"),
                DeclarationHandle.Create(Owner + "deriv_harmonic_zero"),
                H("The slope at the intended center"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the first harmonic f(x) = c + a cos x + b sin x, the derivative at the intended center x = 0 is b."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("pauli-shift-observed-derivative"),
                DeclarationHandle.Create(Owner + "quarter_turn_observed"),
                H("The readout at the executed center"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let g(x) = f(x+δ) for a shared offset δ. The half-difference between g(π/2) and g(−π/2) is y = −a sin δ + b cos δ. This is the derivative of f at δ. The companion cosine coefficient is A = a cos δ + b sin δ, and the coefficient rotation preserves A²+y²."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("pauli-shift-indistinguishable-slopes"),
                DeclarationHandle.Create(Owner + "indistinguishable_slopes"),
                H("The entire curve can fit two opposite slopes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a nonnegative offset bound ε let d = min(ε, π/2). The two true curves R cos(x−d) and R cos(x+d), with offsets d and −d respectively, produce exactly the same function g(x) = R cos x. Both have squared radius R² and their true slopes are R sin d and −R sin d."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("pauli-shift-minimax-recovery"),
                DeclarationHandle.Create(Owner + "uniform_error_is_least"),
                H("Least uniform error from the complete response"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take R,ε ≥ 0 with a²+b² ≤ R² and |δ| ≤ ε. The least attainable uniform absolute error among arbitrary real-valued functions of the entire response is R sin d, with d = min(ε,π/2). The estimator y cos d attains it.")),
                    Paragraph(Text("The two curves in "), Ref(Owner + "indistinguishable_slopes"),
                        Text(" force the larger of the two errors to be at least R sin d. For the upper bound write b = A sin δ + y cos δ. If ε ≤ π/2, the squared length of the error coefficient vector is 1+cos²ε−2 cos ε cos δ ≤ sin²ε. If ε ≥ π/2, the estimator is zero and |b| ≤ R."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("pauli-shift-attained-calibrated-error"),
                DeclarationHandle.Create(Owner + "calibrated_error_is_greatest"),
                H("Attainment by two quarter-turn readings"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With nonnegative R and ε, the estimate y cos d has an attained maximum absolute error R sin d over admissible true curves and offsets."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("pauli-shift-linear-error"),
                DeclarationHandle.Create(Owner + "multiplier_error_is_greatest"),
                H("Exact worst error of each scalar multiplier"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For R,ε ≥ 0 the greatest absolute error of ky is R(1−k) when k ≤ 0 and R√(1+k²−2k cos(min(ε,π))) when k ≥ 0. The coefficient vector attains the support bound on the disk. The offset can be chosen as zero for k ≤ 0 or min(ε,π) for k ≥ 0."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("pauli-shift-unique-multiplier"),
                DeclarationHandle.Create(Owner + "multiplier_error_eq_minimax_error_iff"),
                H("Unique optimal scalar multiplier"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For R > 0 and ε ≥ 0, the exact error of ky equals the minimax value if and only if k = cos(min(ε,π/2)). At the offset d, the squared length equals sin²d + (cos d−k)², so equality forces the correction term to vanish."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("pauli-shift-compatible-readout"),
                DeclarationHandle.Create(Owner + "compatible_slopes_nonempty_iff"),
                H("Feasible quarter-turn readings"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonnegative R and ε, some true slope is compatible with a given y if and only if |y| ≤ R."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("pauli-shift-compatible-interval"),
                DeclarationHandle.Create(Owner + "compatible_slopes_eq_Icc"),
                H("Every compatible slope and both saturation thresholds"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For ε ≥ 0 and |y| ≤ R, put h = √(R²−y²) and e = min(ε,π). The upper endpoint U(y) equals R for y ≥ R cos e and y cos e + h sin e otherwise. The complete compatible slope set is [−U(−y), U(y)].")),
                    Paragraph(Text("At a fixed absolute offset t, the largest slope is y cos t + h sin t when 0 ≤ t ≤ π. Its maximum over allowed offsets occurs at t = min(e, arccos(y/R)) for R > 0. The two-dimensional rectangle of admissible cosine coefficients and offsets is connected. Continuity gives every intermediate slope."))),
                DescribeRole.Theorem))));
}
