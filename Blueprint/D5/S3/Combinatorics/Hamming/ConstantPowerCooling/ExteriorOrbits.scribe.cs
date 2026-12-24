using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class ExteriorOrbitsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorOrbits.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exterior orbit coordinates.",
        H("Regular moving fibers"),
        Blocks(
            Describe.Lean(DescribeId.Create("exterior-orbits"),
                DeclarationHandle.Create(Prefix + "exterior_orbits"),
                H("Offsets of size one or two"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each fixed pencil has seven moving neighbors. Two fixed objects already share two fixed neighbors, so their moving fibers are disjoint and cover the moving side. Each orbit in a fiber has positive size divisible by seven and exhausts the fiber. Using any two origins, incidence depends on the relative group element. The two common points of a fixed block and a moving block include the unique fixed point of the latter precisely when it lies on the former."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FixedTraces"))]));
}
