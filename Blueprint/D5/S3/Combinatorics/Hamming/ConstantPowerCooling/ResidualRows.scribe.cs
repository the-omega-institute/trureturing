using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class ResidualRowsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ResidualRows.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Full point witnesses force all rows to meet the residual block.",
        H("Rows meeting the residual block"),
        Blocks(
            Describe.Lean(DescribeId.Create("residual-rows-meet"),
                DeclarationHandle.Create(Prefix + "residual_rows_meet"),
                H("At most one missed point per meeting row under the avoidance hypothesis"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A full point must miss a point of each block disjoint from its row. "
                    + "Thus a full witness missing a specified point outside the residual block "
                    + "lies on a row meeting that block. If some row avoids it, assume each meeting "
                    + "row has a disjoint partner distinct from the common block. Its intersection "
                    + "with the common block then contains all specified points witnessed on that row. "
                    + "Linearity permits at most one, so seven meeting rows cannot serve eight points."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking"))]));
}
