using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery;

internal sealed class PetzProductSourceOverlapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Physical product-source Petz overlap",
        H("Product-source ordinary Petz trace bound"),
        Blocks(Describe.Lean(
            DescribeId.Create("ordinary-petz-product-source-trace-bound"),
            DeclarationHandle.Create("D5/S3/Quantum/Recovery/PetzProductSourceOverlap.ordinaryPetz_trace_bound"),
            H("The common purification factor controls the physical trace error"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("For finite retained and environment indices, a positive retained reference Q, a positive environment factor kappa, a positive-semidefinite source P of unit trace, and a positive-semidefinite joint reference with retained marginal Q, the actual ordinary Petz output for the partial trace has squared trace distance at most four times one minus the squared norm of the common purification overlap. The overlap also lies below the Uhlmann quantity for the source and recovered state.")),
            DescribeRole.Theorem))));
}
