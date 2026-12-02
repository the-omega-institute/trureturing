using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.RecordProfile;
internal sealed class BudgetRoundTransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The analytic bound applies to an occupied stochastic branch.", H("The analytic bound applies to an occupied stochastic branch"),
        Blocks(Describe.Lean(DescribeId.Create("analytic-worst-branch"),
            DeclarationHandle.Create("D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/BudgetRoundTransfer.analytic_worst_branch"),
            H("The analytic bound applies to an occupied stochastic branch"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("If there is at most one encoder flag per eight labels, an occupied branch has mass at least eight. Summing over eight-subsets handles larger deterministic supports, and a sign-linearized rounding argument extends the normalized Fourier bound to stochastic rows."))),
            DescribeRole.Theorem))));
}
