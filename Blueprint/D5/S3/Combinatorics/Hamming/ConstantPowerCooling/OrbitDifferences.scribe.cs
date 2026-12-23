using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class OrbitDifferencesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitDifferences.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Differences of moving block rows.",
        H("Counting common points"),
        Blocks(
            Describe.Lean(DescribeId.Create("orbit-differences"),
                DeclarationHandle.Create(Prefix + "orbit_differences"),
                H("A single formula for all shifts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In each moving point fiber, a coordinate contributes when it belongs to the first offset set and its translate back belongs to the second. Orbit injectivity and the disjoint fiber cover identify their sum with the moving part of the intersection. Add one fixed point exactly when the two blocks have the same fixed neighbor. Distinct fibers give two differences at every shift. Within one row the counts are one away from zero and ten at zero."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorOrbits"))]));
}
