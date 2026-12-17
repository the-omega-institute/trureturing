using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild;

internal sealed class RankLowerBoundDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A rank lower bound from the matching trace Gram matrix",
        H("A rank lower bound from the matching trace Gram matrix"),
        Blocks(Describe.Lean(
            DescribeId.Create("unbounded-child-gram-rank-bound"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RankLowerBound.lower_bound_of_matching_gram"),
            H("The recovered support forces an individual rank bound"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The Hermitian source factors have a common nonzero pair sum, a plus sum equal to 4k/(2k+1) times that pair sum, and zero trace pairing within each pair. A positive semidefinite family with the same Gram data and individual ranks at most h then satisfies k+1 ≤ h. The trace identity on the support forces its dimension to be a positive multiple of 2k+1."))),
            DescribeRole.Theorem))));
}
