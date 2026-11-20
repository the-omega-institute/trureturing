using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.PeriodicMPS.Reflection;

internal sealed class HardCoreCollisionLipschitzDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/PeriodicMPS/Reflection/HardCoreCollisionLipschitz";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A Lipschitz decoder on both collision branches",
        H("A Lipschitz decoder on both collision branches"),
        Blocks(
            Describe.Lean(DescribeId.Create("hardcorecollisionlipschitz-exists-lipschitz-moving-axis-collision-family"),
                DeclarationHandle.Create(Module + ".exists_lipschitz_moving_axis_collision_family"),
                H("A Lipschitz decoder on both collision branches"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every ring length at least seven, both branches approach the hard-core witness and share their adjacent observation. An ambient Lipschitz decoder recovers the seven real coordinates on both branches."))),
                DescribeRole.Theorem))));
}
