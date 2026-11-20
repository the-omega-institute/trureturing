using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks.PeriodicMPS.Reflection;

internal sealed class HardCoreRotatedCollisionsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/PeriodicMPS/Reflection/HardCoreRotatedCollisions";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Seven real parameters of actual colliding rays",
        H("Seven real parameters of actual colliding rays"),
        Blocks(
            Describe.Lean(DescribeId.Create("hardcorerotatedcollisions-exists-moving-axis-actual-collision-family"),
                DeclarationHandle.Create(Module + ".exists_moving_axis_actual_collision_family"),
                H("Seven real parameters of actual colliding rays"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two on-site rotation coordinates extend the conjugate family to seven real parameters. The observed Bloch plane determines the rotation axis and the unrotated full projector determines the other five parameters."))),
                DescribeRole.Theorem))));
}
