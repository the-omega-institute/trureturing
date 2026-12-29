using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class SparseChannelMarginalSplitDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "SparseChannelMarginalSplit", H("Sparse active categorical slots preserve pooled signed marginals including defaults."), Blocks(
            Describe.Lean(DescribeId.Create("split-marginal-iff"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/SparseChannelMarginalSplit.split_marginal_iff"),
                H("split marginal iff"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Exact split marginal equivalence including defaults, under equal total mass."))), DescribeRole.Theorem))));
}
