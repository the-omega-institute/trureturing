using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;

internal sealed class ProjectionIndexDualityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Native Gram identities, exact normalized index comparison and elementary integer threshold. This records the scalar core for a separate written operational projection-index argument; it does not specify or reconstruct quantum channels.",
        H("Exact Gram residual, projection-index product bound and finite binomial turn comparison"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("gram-residual"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.gram_residual"),
                H("Exact Gram determinant residual"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Writing A=sum h_i squared, B=sum m_i squared, C=sum h_i m_i, the sum of squares of B h_i minus C m_i equals B(AB-C squared)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("gram-product-bound"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.gram_product_bound"),
                H("Dimension product bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The square of the dimension pairing is at most the product of the corresponding squared-norm sums."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("gram-product-eq-iff"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.gram_product_eq_iff"),
                H("Exact proportionality criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On a nonempty finite support with positive m_i, this product bound is an equality exactly when all h_i equal a common scalar times m_i."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("defect-compose"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.defect_compose"),
                H("Exact normalized defect composition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonzero real R and S, the normalized defect of RS equals that of R plus the defect of S weighted by the reciprocal of R."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("one-block-product"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.one_block_product"),
                H("One-block product identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The square of a single dimensional product equals the product of the squared factors."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normalized-index-bound"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.normalized_index_bound"),
                H("Normalized product-index bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive h_i,m_i on nonempty support, the normalized loss determined by their squared pairing is bounded above by that determined by the product of their squared-norm sums."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normalized-index-eq-iff"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.normalized_index_eq_iff"),
                H("Exact normalized proportionality criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive h_i,m_i on nonempty support, the two normalized losses are equal exactly when the vectors are proportional."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("one-block-normalized"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.one_block_normalized"),
                H("One-block normalized identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a single block the normalized losses determined by the squared pairing and the product of squared factors coincide."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binomial-ratio-turn"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.binomial_ratio_turn"),
                H("Exact additive binomial turn criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For natural b at most N, the indicated neighboring product comparison holds exactly when 30b+13 is at most 17N."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binomial-ratio-turn-sub"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality.binomial_ratio_turn_sub"),
                H("Exact subtraction binomial turn criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive natural N and b at most N, the comparison is equivalent to 30b being at most 17N minus 13. Positivity of N is needed to avoid natural subtraction truncation."))),
                DescribeRole.Theorem))));
}
