using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class BranchParityFourierTransportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "BranchParityFourierTransport", H("Exact branch parity transport and total variation"), Blocks(
            Describe.Lean(DescribeId.Create("transport-involutive"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/BranchParityFourierTransport.transport_involutive"),
                H("Coordinate transport involution"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The coordinate-dependent increment translation is its own inverse."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("transport-parity"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/BranchParityFourierTransport.transport_parity"),
                H("Observation cut parity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The parity of the translated label is its original parity plus the sum over all observation cut coordinates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("transport-character"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/BranchParityFourierTransport.transport_character"),
                H("Observation cut character"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The binary parity character factors over coordinate-dependent cut masks."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("variable-mask-fourier"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/BranchParityFourierTransport.variable_mask_fourier"),
                H("Variable mask Fourier factorization"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact finite independent increment character sums factor with a separate mask at each edge."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("branch-likelihood-literal"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_likelihood_literal"),
                H("Literal root and increment likelihood"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The full label observation likelihood equals the literal sum over root and increment assignments."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("branch-likelihood-fourier"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_likelihood_fourier"),
                H("Exact Fourier branch likelihood"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal likelihood separates a mass product and signed observation cut character product, for arbitrary coordinate path incidence sets."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("branch-flag-fourier"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_flag_fourier"),
                H("Flag likelihood with heterogeneous masks"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact likelihood retains both branches of each actual agreement flag."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("branch-fixed-flag-tv"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_fixed_flag_tv"),
                H("Fixed-flag total variation contribution"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Summing over combined labels at each flag vector yields the absolute product of cut characters."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("branch-tv"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_tv"),
                H("Full branch total variation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Summing all retained flags factors total variation as the product of local absolute character sums."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("branch-all-cut-tv"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_all_cut_tv"),
                H("Exact all-cut observation law"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The total variation factor is one on empty or full cuts. On every nontrivial cut it is twice the success mass when the mask contains the cut or its complement, and zero otherwise. This is the independent increment observation model, not a claim about correlated chord flags."))), DescribeRole.Theorem)
        )));
}
