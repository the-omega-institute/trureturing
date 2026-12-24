using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class ExteriorIncidenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorIncidence.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exterior incidence after seven-point closure.",
        H("Seven classes on each side"),
        Blocks(
            Describe.Lean(DescribeId.Create("exterior-incidence"),
                DeclarationHandle.Create(Prefix + "exterior_incidence"),
                H("Row and column degrees of the exterior blocks"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Start with six rows meeting a fixed seven-point set in four points each. Closure supplies a seventh core row. Each exterior row has a unique core point and each exterior point has a unique core row. Both partitions have seven classes of size seven. In the block indexed by a core point and a core row, all row and column degrees are one if the point belongs to the row and two otherwise."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SevenPointClosure"))]));
}
