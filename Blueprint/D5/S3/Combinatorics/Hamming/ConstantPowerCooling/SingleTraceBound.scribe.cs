using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class SingleTraceBoundDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SingleTraceBound.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Single-center traces admit too few double incidences for either three-center profile.",
        H("The three-center obstruction"),
        Blocks(
            Describe.Lean(DescribeId.Create("three-center-obstruction"),
                DeclarationHandle.Create(Prefix + "three_center_obstruction"),
                H("A maximum-degree bound on witnesses"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Choose a trace with the most witnesses. Its neighboring traces share no "
                    + "witness because nine forbidden points leave only one possible contact "
                    + "on the chosen trace. The remaining traces therefore cover every witness. "
                    + "The resulting product bound permits at most 56 witnesses for fifteen "
                    + "traces and 42 for thirteen, below both required counts."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking"))]));
}
