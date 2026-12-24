using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class CompletionUniquenessDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionUniqueness.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A unique completion on support A.",
        H("Six points determine the missing rows"),
        Blocks(
            Describe.Lean(DescribeId.Create("example-completion-unique"),
                DeclarationHandle.Create(Prefix + "example_completion_unique"),
                H("Uniqueness of the unordered pair"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Rows 0, 1, 3 and 25 use each of the points 18, 20, 26, 27, 38 and 45 a positive even number of times. The two new rows must cover all six points. Each available row covers at most three, and only rows 41 and 43 attain three. Hence every completion equals the pair already exhibited."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionExample"))]));
}
