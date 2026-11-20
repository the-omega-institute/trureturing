using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.PeriodicMPS;

internal sealed class PeriodicMPSPrimitiveCollisionTransferDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/PeriodicMPS/PeriodicMPSPrimitiveCollisionTransfer";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The common marginal and strictly positive transfer",
        H("The common marginal and strictly positive transfer"),
        Blocks(
            Describe.Lean(DescribeId.Create("periodicmpsprimitivecollisiontransfer-transferstep-twice-posdef"),
                DeclarationHandle.Create(Module + ".transferStep_twice_posDef"),
                H("The common marginal and strictly positive transfer"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For either core, two transfer steps send each nonzero positive semidefinite bond matrix to a positive definite bond matrix. The common observed marginal has spectrum 1/25, 4/25, 4/25 and 16/25."))),
                DescribeRole.Theorem))));
}
