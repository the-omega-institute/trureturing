using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress;

internal sealed class FiniteReaderDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact four-digit planar phase table.",
        H("The four-digit phase table"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("planar-phase-unit-values"),
                DeclarationHandle.Create(Module + "coordinates_distinct_and_unit"),
                H("The ten unit phases"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The ten prescribed rational planar coordinates are distinct and have norm one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("planar-phase-table-masses"),
                DeclarationHandle.Create(Module + "table_mass"),
                H("Exact masses of the ten phase labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each table entry acts on an actual integer subdivision frame. Summing its determinant mass gives the target probability for each label."))),
                DescribeRole.Theorem))));
}
