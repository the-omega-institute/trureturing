using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.PeriodicMPS;

internal sealed class PeriodicMPSPrimitiveCollisionRankDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/PeriodicMPS/PeriodicMPSPrimitiveCollisionRank";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rank eight at both primitive collision cores",
        H("Rank eight at both primitive collision cores"),
        Blocks(
            Describe.Lean(DescribeId.Create("periodicmpsprimitivecollisionrank-isingobservationjacobian-rank"),
                DeclarationHandle.Create(Module + ".isingObservationJacobian_rank"),
                H("Rank eight at both primitive collision cores"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Both cores have a rank-eight real Jacobian of the nine Pauli readouts of the normalized two-site marginal at all lengths at least seven."))),
                DescribeRole.Theorem))));
}
