using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.PeriodicMPS.Reflection;

internal sealed class HardCoreMovingAxisDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/PeriodicMPS/Reflection/HardCoreMovingAxis";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The reflection plane is visible near the independent-set state",
        H("The reflection plane is visible near the independent-set state"),
        Blocks(
            Describe.Lean(DescribeId.Create("hardcoremovingaxis-witness-planeminor-neg"),
                DeclarationHandle.Create(Module + ".witness_planeMinor_neg"),
                H("The reflection plane is visible near the independent-set state"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A specified minor of the Bloch vector and its image under the correlation matrix is strictly negative at the equal-weight witness for every length at least seven."))),
                DescribeRole.Theorem))));
}
