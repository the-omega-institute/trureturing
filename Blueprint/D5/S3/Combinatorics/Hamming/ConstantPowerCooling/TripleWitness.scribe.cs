using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class TripleWitnessDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TripleWitness.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three shared rows on support A.",
        H("Sharpness of the four-row threshold"),
        Blocks(
            Describe.Lean(DescribeId.Create("triple-witness"),
                DeclarationHandle.Create(Prefix + "triple_witness"),
                H("Two distinct extensions of one triple"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Start with rows 0, 1 and 3. Adjoin either rows 2, 30 and 31 or rows 25, 41 and 43. The kernel checks that each set has six rows, every used point has odd multiplicity and the intersection has size three."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionExample"))]));
}
