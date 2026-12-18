using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class PhysicalQuotientRankGapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A conditional rank-two Gram margin at the calibrated four-record benchmark",
        H("A conditional rank-two Gram margin at the calibrated four-record benchmark"), Blocks(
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
                H("Scalar block bounds and Frobenius transport yield a strict rank-two margin"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The scalar block inequalities include t=49/156+δ and leakage ℓ≤39δ/4. The Frobenius distance from the retained two-row Gram to diag(38/13,22/39,20/39) must be at most err, with err≤2(p+4δ) for the scalar error p in the theorem. A common null vector for the two rows then gives t>49/156+1/404."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-rank-gap-robust"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.perturbed_actual_rank_two_margin"),
                H("Perturbed leakage and error bounds give a rank-two margin of 1/500"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For 0≤η≤1/20000 the leakage premise becomes 0≤ℓ≤(39/4)(δ+(41/13)η), and the error bound becomes err≤2(p+4|δ|+8η). With the other displayed block inequalities and the same Frobenius transport bound, the resulting inequality is t>49/156+1/500."))), DescribeRole.Theorem))));
}
