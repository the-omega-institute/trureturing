using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKNormalizerReplayDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKNormalizerReplay";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Read the selected normal form through the same finite word-network replay as proof acceptance.",
        H("Read the shared normalizer in proof replay"),
        Blocks(
            Paragraph(Text("Replay uses the fixed shared normalizer and its five-register initial tape. "
                + "The first register receives the canonical context and term bits.")),
            Describe.Lean(DescribeId.Create("complete-replay"),
                DeclarationHandle.Create($"{Module}.complete_replay"),
                H("Well-typed input yields the selected normal form at an exact threshold"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every fuel value below the positive threshold reports exhaustion. "
                    + "At the threshold and above, the verifier decodes the actual tape and sees "
                    + "a true halt, the original context and the unique normal form selected by the "
                    + "source strategy. This supplies the evaluator observation in proof acceptance. "
                    + "The checking machine supplies the type observation."))),
                DescribeRole.Theorem))));
}
