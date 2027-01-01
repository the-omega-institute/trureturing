using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKGoalCodecDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKGoalCodec";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact input for finite typed SK proof search",
        H("Exact input for finite typed SK proof search"),
        Blocks(
            Paragraph(Text("A request carries one formula and a finite ordered list of "
                + "assumptions. The goal precedes the assumptions. Each formula uses the "
                + "existing tagged type payload. A one precedes each payload bit and a zero "
                + "ends the field. The length and value code preserves the entire bitstring.")),
            Describe.Lean(
                DescribeId.Create("exact-goal-request"),
                DeclarationHandle.Create($"{Module}.decode_exact"),
                H("Read the original ordered proof-search request"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every number, ordered type context and goal type, "
                    + "decoding the number yields exactly that context and goal if and only "
                    + "if the number is the encoding of that context and goal. This includes "
                    + "empty contexts and repeated assumptions. The decoder consumes every "
                    + "field, including the last field's terminating bit."))),
                DescribeRole.Theorem),
            Paragraph(Text("This describes the input data of a proof search. The result gives "
                + "a unique interpretation of a successful parse. Running the search and "
                + "checking certificates require their own execution results.")))));
}
