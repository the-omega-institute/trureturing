using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.Topology;

internal sealed class LiteralFlagBlockMarginalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Probability/Topology/LiteralFlagBlockMarginal.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "LiteralFlagBlockMarginal", H("Literal full side-register flag marginals"), Blocks(
            Paragraph(Text("Extend the actual literal flag quantum marginal theorem to a completely arbitrary retained side register. The full complement density matrices impose each diagonal flag block as a matrix-valued marginal sum and isolate every shared-label coherence as a whole operator block. PSD zero incompatibility masks force support on actual finite chains. This works for arbitrary entangled complex matrices and arbitrary side-register dimensions, not only classical traces or block-diagonal global states. The concrete tetrahedral matrix-valued fibre rank classification is a separate application.")),
            Describe.Lean(DescribeId.Create("full-density"), DeclarationHandle.Create(Prefix + "FullDensity"),
                H("full density"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Full tensor-product density-matrix carrier retaining the entire side register."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("block-at"), DeclarationHandle.Create(Prefix + "blockAt"),
                H("block at"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual side-register matrix block at two full flag indices."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("block-slice"), DeclarationHandle.Create(Prefix + "blockSlice"),
                H("block slice"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Scalar matrix slice at fixed retained side-register row and column."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("trace-block"), DeclarationHandle.Create(Prefix + "traceBlock"),
                H("trace block"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual complete complement quantum partial trace retaining every side-register matrix entry."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("block-marginal"), DeclarationHandle.Create(Prefix + "blockMarginal"),
                H("block marginal"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Literal matrix-valued diagonal marginal sum over the omitted flag coordinate."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("trace-block-diag-entry"), DeclarationHandle.Create(Prefix + "trace_block_diag_entry"),
                H("trace block diag entry"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The full reduced diagonal flag entry equals the matrix-valued marginal block."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("block-diagonal"), DeclarationHandle.Create(Prefix + "blockDiagonal"),
                H("block diagonal"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual block-diagonal full reduced matrix with arbitrary side-register operator blocks."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("block-chain-support"), DeclarationHandle.Create(Prefix + "BlockChainSupport"),
                H("block chain support"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Whole side-register blocks outside the physical complete-chain basis vanish."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("block-shared-zero"), DeclarationHandle.Create(Prefix + "BlockSharedZero"),
                H("block shared zero"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every distinct shared-label flag pair has zero entire side-register coherence block."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("block-slice-psd"), DeclarationHandle.Create(Prefix + "block_slice_psd"),
                H("block slice psd"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each side-register diagonal-index slice of the full PSD matrix is PSD."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("block-zero-mask-support"), DeclarationHandle.Create(Prefix + "block_zero_mask_support"),
                H("block zero mask support"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual zero incompatible marginal blocks force full PSD chain support."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("block-support-slice"), DeclarationHandle.Create(Prefix + "block_support_slice"),
                H("block support slice"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Full block chain support restricts to each scalar retained-index slice."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("block-offdiag-trace-iff"), DeclarationHandle.Create(Prefix + "block_offdiag_trace_iff"),
                H("block offdiag trace iff"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All complete reduced offdiagonal flag blocks vanish iff all actual shared-label coherence blocks vanish."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("block-marginal-iff"), DeclarationHandle.Create(Prefix + "block_marginal_iff"),
                H("block marginal iff"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact full block-diagonal quantum marginal feasibility on any complete locally unique chain carrier."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-face-block-marginal-iff"), DeclarationHandle.Create(Prefix + "actual_face_block_marginal_iff"),
                H("actual face block marginal iff"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual original finite face complexes satisfy the complete side-register block marginal equivalence."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("block-marginal-full-sum"), DeclarationHandle.Create(Prefix + "block_marginal_full_sum"),
                H("block marginal full sum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Reindex the actual diagonal block trace as a complete scalar coordinate marginal sum of matrices."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("block-marginal-supported-sum"), DeclarationHandle.Create(Prefix + "block_marginal_supported_sum"),
                H("block marginal supported sum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On a supported state restrict the full matrix block sum to the exact literal top-chain incidence carrier."))), DescribeRole.Theorem)
        )));
}
