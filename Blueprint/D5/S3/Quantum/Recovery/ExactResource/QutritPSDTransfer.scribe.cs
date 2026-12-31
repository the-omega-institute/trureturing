using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ExactResource;
internal sealed class QutritPSDTransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "QutritPSDTransfer", H("Positive-semidefinite qutrit support transfer"), Blocks(
            Paragraph(Text("The universal qutrit incoherent Kraus upper-bound argument uses a removable genuine positive-semidefinite rank-one component on an overlap. These results prove the exact local matrix step through spectral Gram factorization, matrix-image rank-nullity, unit preimage normalization and a complementary orthogonal projection. No rank reduction or feasibility conclusion is assumed.")),
            Describe.Lean(DescribeId.Create("gram-sub-outer-psd"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer.gram_sub_outer_psd"),
                H("Actual PSD residual after removal of a unit-preimage outer product"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The complementary projection is Hermitian idempotent, so the residual matrix is a genuine Gram matrix of the projected factor."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("range-zero-coordinate"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer.range_zero_coordinate"),
                H("Rank-two image meets a prescribed coordinate hyperplane"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Rank-nullity in the actual finite matrix image yields a nonzero image vector vanishing on any one given coordinate."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psd-gram-factor"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer.psd_gram_factor"),
                H("Exact spectral Gram factorization of any positive-semidefinite qutrit block"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The spectral theorem and square roots of nonnegative eigenvalues give an actual matrix Gram factor."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psd-rank-two-transfer"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer.psd_rank_two_transfer"),
                H("Nonzero rank-one transfer on a two-coordinate overlap"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every actual PSD qutrit block of rank at least two admits nonzero rank-one removal vanishing on a prescribed missing coordinate, with PSD residual."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psd-rank-three-transfer"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritPSDTransfer.psd_rank_three_transfer"),
                H("Nonzero rank-one transfer on a one-coordinate overlap"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every full-rank PSD qutrit block admits removal supported exclusively on a prescribed single coordinate, with PSD residual."))), DescribeRole.Theorem)
        )));
}
