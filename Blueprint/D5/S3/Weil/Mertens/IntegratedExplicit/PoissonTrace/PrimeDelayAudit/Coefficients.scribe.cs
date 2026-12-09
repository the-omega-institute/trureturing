using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit;

internal sealed class CoefficientsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sum of the weighted geometric coefficients",
        H("The sum of the weighted geometric coefficients"),
        Blocks(Describe.Lean(
            DescribeId.Create("geometric-coefficient-total"),
            DeclarationHandle.Create("D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/Coefficients.coefficient_sum"),
            H("The sum of the weighted geometric coefficients"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The geometric coefficient sum controls errors carried by the calibrated lag reading."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("paired-geometric-residual"),
            DeclarationHandle.Create("D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/Coefficients.residual_tail_sum"),
            H("The residual after eliminating the second multiplier"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The paired coefficients give the explicit norm bound for the preconditioned reading."))),
            DescribeRole.Theorem))));
}
