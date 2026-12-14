using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class ArrayDefectDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ArrayDefect.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Missing row-column intersections and unused points have a fixed total.",
        H("The array defect identity"),
        Blocks(
            Describe.Lean(DescribeId.Create("array-defect"),
                DeclarationHandle.Create(Prefix + "array_defect"),
                H("Counting traces on 101 points"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The fourteen traces and the separate nine-set give 149 incidences. "
                    + "Each nonempty row-column intersection contributes exactly one double count. "
                    + "Disjointness within each family makes these points distinct. Subtracting the "
                    + "101 available points gives 48, so the number of missing intersections plus "
                    + "the number of unused points equals the grid size minus 48."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking"))]));
}
