using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class ExteriorWitnessDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorWitness.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A cyclic exterior matrix.",
        H("Local conditions and cross-group pairs"),
        Blocks(
            Describe.Lean(DescribeId.Create("exterior-witness"),
                DeclarationHandle.Create(Prefix + "exterior_witness"),
                H("The zero-split witness"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the cyclic Fano difference set with offsets zero, one and three. In those blocks add translations by one, two and three respectively to the identity matching. Each translation visits all seven indices. The local row and column intersections are one, but index-zero rows from distinct groups meet in seven exterior points. This violates the required cross-group intersection of two."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorFactors"))]));
}
