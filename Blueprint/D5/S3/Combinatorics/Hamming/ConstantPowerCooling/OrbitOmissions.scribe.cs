using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class OrbitOmissionsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitOmissions.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Pair avoidance forces enough distinct labels for the possible orbit traces.",
        H("Omitted pairs"),
        Blocks(
            Describe.Lean(DescribeId.Create("orbit-trace-labels"),
                DeclarationHandle.Create(Prefix + "orbit_trace_labels"),
                H("Counting pairs by label"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A trace that fills its label set leaves only the complement available "
                    + "for omitted pairs. These complements must together cover every pair "
                    + "in the orbit, giving a lower bound on the number of labels."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("seven-orbit-obstruction"),
                DeclarationHandle.Create(Prefix + "seven_orbit_obstruction"),
                H("Seven labels cannot cover twenty-one pairs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On seven points each five-point trace leaves a single pair. "
                    + "The twenty-one possible pairs require more than seven labels."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking"))]));
}
