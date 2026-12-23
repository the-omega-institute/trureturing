using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.OrderPolytope;

internal sealed class DeletionWindowVolumeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/OrderPolytope/DeletionWindowVolume";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The logarithmic mass is the survival volume of the deletion window.",
        H("Window survival volume"),
        Blocks(Describe.Lean(
            DescribeId.Create("transformedmass-eq-volume-deletionevent"),
            DeclarationHandle.Create(Module + ".transformedMass_eq_volume_deletionEvent"),
            H("Window survival volume"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                    Paragraph(Text("The logarithmic change of variables identifies the weighted section mass with the "
                        + "volume of the deletion event at the corresponding threshold. The identification "
                        + "preserves the comparisons within each block and between the incomparable block and the "
                        + "predecessor and successor blocks."))),
            DescribeRole.Theorem))));
}
