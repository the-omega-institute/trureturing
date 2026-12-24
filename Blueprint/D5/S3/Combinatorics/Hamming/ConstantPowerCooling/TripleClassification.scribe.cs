using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class TripleClassificationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TripleClassification.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ten triples on six labels.",
        H("Uniqueness of the triple multiplicities"),
        Blocks(
            Describe.Lean(DescribeId.Create("complementary-triples"),
                DeclarationHandle.Create(Prefix + "complementary_triples"),
                H("Complementary multiplicities sum to one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Suppose ten triples cover each pair of six labels twice. For a partition into two triples the nine crossing pairs contribute eighteen incidences. Each mixed triple contributes two, leaving exactly one triple supported on one side."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("triple-classification"),
                DeclarationHandle.Create(Prefix + "triple_classification"),
                H("One pattern up to relabelling"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Triples through zero define a graph of degree two on five labels. The kernel checks the binary edge choices against twelve relabellings of the six-row pattern. Complementation determines the remaining multiplicities."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowObstruction"))]));
}
