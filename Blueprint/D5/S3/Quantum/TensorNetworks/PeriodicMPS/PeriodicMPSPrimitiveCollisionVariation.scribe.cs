using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.PeriodicMPS;

internal sealed class PeriodicMPSPrimitiveCollisionVariationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/PeriodicMPS/PeriodicMPSPrimitiveCollisionVariation";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The normalized marginal variation at the primitive collision",
        H("The normalized marginal variation at the primitive collision"),
        Blocks(
            Describe.Lean(DescribeId.Create("periodicmpsprimitivecollisionvariation-normalizedmarginal-deriv-eq-seven"),
                DeclarationHandle.Create(Module + ".normalizedMarginal_deriv_eq_seven"),
                H("The normalized marginal variation at the primitive collision"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Transfer stabilization makes the marginal derivative at each of the colliding cores equal to its length-seven value at every length at least seven."))),
                DescribeRole.Theorem))));
}
