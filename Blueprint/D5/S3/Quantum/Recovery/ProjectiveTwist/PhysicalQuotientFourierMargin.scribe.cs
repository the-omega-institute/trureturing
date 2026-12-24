using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class PhysicalQuotientFourierMarginDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A physical rank-two source has an exact quotient-positive Fourier margin",
        H("A physical rank-two source has an exact quotient-positive Fourier margin"), Blocks(
            Describe.Lean(DescribeId.Create("rt-quotient-actual-source"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.actual_source_gram"),
                H("The four-mode source is the literal two-spinor Gram"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The source has weights three quarters and one quarter in two Fourier modes. These are the squared norms of the two literal spinor components. The companion chart begins with actual source rays, not an unphysical Hermitian comparison matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-quotient-scalar-optima"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.scalar_relaxation_optima"),
                H("The two scalar relaxation minima are one ninth and forty-nine over one hundred fifty-six"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each four-mode simplex has an exact dual and an attaining weight vector. Squaring the source convolves its coefficients before checking companion positivity. The loose scalar optimizer gives an opposite-label quotient of fourteen ninths, which exceeds the modulus bound for a unit-diagonal positive companion."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-quotient-literal-attainment"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.quotient_literal_coherent"),
                H("The attaining witness yields the actual off-diagonal phase mixture"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiplication of literal Fourier readouts wraps coefficients modulo four exactly. The nontrivial fourth-root identity yields the correct complex coherent entry at each ordered off-diagonal difference, not just its modulus."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-quotient-matrix-attainment"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.quotient_matrix_attainment"),
                H("A positive unit-diagonal companion attains the calibration at forty-nine over one hundred fifty-six"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At the quarter-latitude source, the companion is a sum of three Fourier outer products with positive weights. The calibrated matrix is the positive outer product of the first nonconstant Fourier mode scaled by forty-nine over one hundred fifty-six. The witness uses three companion modes."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-quotient-entrywise-perturbation"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.entrywise_fourier_error"),
                H("The literal Fourier perturbation uses twelve off-diagonal terms"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two compared squared-source tables have equal diagonals. A unit-modulus probe weighs each of the sixteen ordered entries by one sixteenth. If the companion entries have modulus at most one, the three-quarters bound follows from the twelve off-diagonal discrepancies."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-quotient-perturbed-exclusion"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.matrix_perturbed_quotient_margin"),
                H("The Fourier margin excludes a quantitative noncirculant neighborhood"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Keep the same Fourier probes on the positive unit-diagonal companion matrix. Assume that each companion entry has modulus at most one. The perturbed squared source keeps the reference diagonal, and its off-diagonal discrepancies are bounded by η. Positivity of the calibrated table then forces t≥49/156−(41/13)η, so t exceeds one quarter when η<5/246."))), DescribeRole.Theorem))));
}
