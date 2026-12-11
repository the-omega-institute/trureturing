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
            Describe.Lean(DescribeId.Create("rt-quotient-loose-optimum"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.loose_optimum"),
                H("The loose phase-relaxed chart has a sharp one-ninth benchmark"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact four-mode scalar dual and its attaining weights give a one-ninth optimum. The literal opposite-label companion ratio is fourteen ninths, so this optimizer does not come from a positive unit-diagonal companion quotient."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-quotient-physical-optimum"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.quotient_optimum"),
                H("Keeping companion positivity raises the exact benchmark above a quarter"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual squared Hadamard source convolves its Fourier coefficients. The dual identity and witness give the sharp value forty-nine over one hundred fifty-six in the quotient-positive convex problem. Cyclic averaging reducing arbitrary feasible matrices to the displayed Fourier simplex is written, not a formal group-level theorem in this module."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-quotient-literal-attainment"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.quotient_literal_coherent"),
                H("The attaining witness yields the actual off-diagonal phase mixture"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiplication of literal Fourier readouts wraps coefficients modulo four exactly. The nontrivial fourth-root identity yields the correct complex coherent entry at each ordered off-diagonal difference, not just its modulus."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-quotient-entrywise-perturbation"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.entrywise_fourier_error"),
                H("The literal Fourier perturbation uses twelve off-diagonal terms"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two compared squared-source tables have equal diagonals. A unit-modulus probe weighs each of the sixteen ordered entries by one sixteenth. If the companion entries have modulus at most one, the three-quarters bound follows from the twelve off-diagonal discrepancies."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-quotient-perturbed-exclusion"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.perturbed_subquarter_excluded"),
                H("The Fourier margin excludes a quantitative noncirculant neighborhood"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Keep the same Fourier probes on each positive phase matrix, without diagonalizing the perturbed source. The dual allows the stated entrywise squared-source tolerance. This excludes an open neighborhood in the original target gauge but not arbitrary sources or general resource recovery."))), DescribeRole.Theorem))));
}
