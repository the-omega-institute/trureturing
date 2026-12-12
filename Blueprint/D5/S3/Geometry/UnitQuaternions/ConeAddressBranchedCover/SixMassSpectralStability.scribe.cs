using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class SixMassSpectralStabilityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Spectral concentration from the six address readings",
        H("Spectral concentration from six address readings"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("six-readings-leading-eigenvalue"),
                DeclarationHandle.Create(Owner + ".largest_eigenvalue_from_six_readings"),
                H("Leading eigenvalue from a six-reading residual"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a trace-one positive semidefinite matrix on the eight addresses with positive first-side, second-side and cross-side masses. Write x, y and z for the three masses and α, β and γ for their equal-corner shares. Fix 0 < t < 1. Set c = z/(2√(xy)), d = √(2(1 − c)), D = β − 1/4 + t²(α − 1/4) − 2tc(γ − 1/4), and e = (√x + √y)(2√D + d)/(1 − t) + √y d. Then D ≥ 0. When e < 1, the largest eigenvalue is at least √(1 − e²)/(√(1 − e²) + √7 e).")),
                    Paragraph(Text("In an eight-column Gram factorization, sum and normalize the four row outer products on each side. Their squared and paired Frobenius products reproduce the measured masses and shares. Centering the two families controls a rank-one comparison at some corner. Ordered spectral perturbation and the trace-one condition turn the tail estimate into the claimed leading eigenvalue bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-readings-interchanged-sides"),
                DeclarationHandle.Create(Owner + ".largest_eigenvalue_from_six_readings_swapped"),
                H("The spectral bound with the two address sides interchanged"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the same setting, interchange x and y and interchange α and β. The cross-side mass z, share γ and coarse cosine c are fixed. The resulting residual D′ = α − 1/4 + t²(β − 1/4) − 2tc(γ − 1/4) is nonnegative. Set e′ = (√x + √y)(2√D′ + d)/(1 − t) + √x d. If e′ < 1, the largest eigenvalue of the original density is at least √(1 − e′²)/(√(1 − e′²) + √7 e′)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-readings-ninety-seven-percent"),
                DeclarationHandle.Create(Owner + ".half_parameter_certificate"),
                H("A leading eigenvalue above ninety-seven percent"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At parameter one half, a coarse cosine at least one minus one millionth and a residual at most one millionth imply that the largest eigenvalue is strictly above ninety-seven hundredths. The calculation uses positive measured group masses and the fact that their sum is one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exact-coarse-spectral-stability"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability.largest_eigenvalue_exact_coarse_boundary"),
                H("A leading eigenvalue bound at exact coarse saturation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Coarse saturation forces the two normalized side frames to coincide. The common-frame residual D is nonnegative, and the largest eigenvalue is at least 1 − 1536 D for the full positive-coarse-mass domain. The shared-frame estimate controls the trace of the spectral tail."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("centred-endpoint-density-rank-bounds"),
                DeclarationHandle.Create(Owner + ".centred_endpoint_density_rank_bounds"),
                H("Rank bounds on the exact coarse boundary"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a trace-one positive density with positive side masses and coarse saturation, equality in the centred overlap bound implies rank at most four. The rank is at most one when either share equals the minimal quarter or the two shares differ. It is at most two when the cross-side share lies below one quarter."))),
                DescribeRole.Theorem))));
}
