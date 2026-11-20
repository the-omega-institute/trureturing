using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.PeriodicMPS;

internal sealed class PeriodicMPSPrimitiveCollisionRankDataDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/PeriodicMPS/PeriodicMPSPrimitiveCollisionRankData";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An exact Jacobian certificate",
        H("An exact Jacobian certificate"),
        Blocks(
            Describe.Lean(DescribeId.Create("periodicmpsprimitivecollisionrankdata-integer-minor-inverse"),
                DeclarationHandle.Create(Module + ".integer_minor_inverse"),
                H("An exact Jacobian certificate"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The selected integer minor of the Pauli readout Jacobian admits the displayed scaled inverse at each of the two cores."))),
                DescribeRole.Theorem))));
}
