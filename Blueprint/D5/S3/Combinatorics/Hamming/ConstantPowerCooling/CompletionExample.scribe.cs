using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class CompletionExampleDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionExample.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A nonempty family of completions.",
        H("An explicit example on support A"),
        Blocks(
            Describe.Lean(DescribeId.Create("example-parameters"),
                DeclarationHandle.Create(Prefix + "example_parameters"),
                H("The finite design"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Decode support A on bit positions zero through 55. Its 56 distinct rows have size eleven and every two distinct rows share exactly two points."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("example-completion"),
                DeclarationHandle.Create(Prefix + "example_completion"),
                H("An explicit two-row completion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Using zero-based indices, rows 41 and 43 complete rows 0, 1, 3 and 25. Each used point occurs an odd number of times among the six rows. The singleton family containing this pair satisfies the completion predicate."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowCompletion"))]));
}
