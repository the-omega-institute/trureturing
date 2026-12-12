using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class PhysicalQuotientRankGapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A physical two-spinor companion is separated from the quotient optimum",
        H("A physical two-spinor companion is separated from the quotient optimum"), Blocks(
            Describe.Lean(DescribeId.Create("rt-rank-gap-phase-square"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.squared_phase_distance"),
                H("The squared Fourier error cancels the mixed leakage"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Separate the preferred phase mode from the remaining block. Conditional on the displayed block bounds, expanding the squared error cancels both the mixed term and the quadratic leakage term."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-rank-gap-two-row-null"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.two_rows_have_kernel"),
                H("Two actual complex rows have a nonzero common kernel"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The three signed cofactors give a kernel vector. When all three vanish, the explicit dependent-row construction also handles zero rows."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-rank-gap-compressed-gram"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.actual_matrix_rank_two_margin"),
                H("The actual retained Gram is excluded throughout a strict gap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The retained space contains three positive reference modes. The generic Frobenius estimate and the literal quadratic Gram identity turn the two-row null vector into an obstruction. The full Fourier-to-affine and positive block transport are documented separately."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-rank-gap-robust"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.perturbed_actual_rank_two_margin"),
                H("The strict rank obstruction tolerates a small source perturbation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The weakened dual controls the total leakage while the entrywise normalized source error provides extra Frobenius slack. The formal endpoint consumes these explicit inequalities rather than assuming stationarity or solving RT generally."))), DescribeRole.Theorem))));
}
